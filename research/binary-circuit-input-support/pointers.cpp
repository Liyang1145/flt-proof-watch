// Standalone check for OpenGoat 214b259e86dc; no network, randomness, or dependencies.
// g gates: pointers are 0..R+g inclusive, with last standing for all larger indices.
// All 16 gate truth tables, independently per gate; assignments x have exactly R bits.
// Build: g++ -std=c++20 -O3 -Wall -Wextra pointers.cpp -o check && ./check
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <unordered_map>
#include <vector>

using namespace std;
using TT = unsigned __int128;
using U = uint64_t;
constexpr int maxr = 7, maxg = 3;
static unsigned bits(unsigned m) { return __builtin_popcount(m); }
struct Stats {
    U ptr=0, circuits=0, assignments=0, equal_to_bound=0, tight_capped=0;
    U duplicate=0, no_inputs=0, out_of_range=0, self_or_future=0, shadow=0;
    U direct_circuits=0, direct_inputs=0, direct_pairs=0, verified_pairs=0;
    U nodes=0, truth_vectors=0;
};
struct Node {
    unsigned deps=0; // every input changed by at least one 1-bit flip, over all op tuples
    vector<TT> value; // chronological tuple of 4-bit tables, early gates in low nibbles
};
struct Test {
    int r, g, last, n;
    TT mask;
    Stats &stats;
    unsigned hi=0;
    U count=0, sharp=0;
    array<TT,maxr> var{};
    array<unsigned, maxr+maxg+1> wire{};
    array<unsigned, maxr+maxg+1> as_bit{};
    array<unsigned, 2*maxg+1> ptr{};
    vector<Node> nodes;
    array<unordered_map<U,unsigned>, maxg> cache;
    Test(int _r,int _g,Stats& s):r(_r),g(_g),last(r+g),n(1<<r),
        mask(n==128 ? ~TT(0) : (TT(1)<<n)-1),stats(s) {
        // Node 0 represents every unavailable wire, including gates not yet evaluated.
        nodes.push_back(Node{0,{0}});
        for (int i=0;i<r;i++) {
            as_bit[i] = 1u<<i;
            for (int x=0;x<n;x++) if ((x>>i)&1) var[i] |= TT(1)<<x;
            wire[i] = nodes.size();
            nodes.push_back(Node{as_bit[i],{var[i]}});
        }
    }
    unsigned support(TT truth) const {
        unsigned deps=0;
        for (int i=0;i<r;i++) {
            // At each x with x_i=0, compare x and x + 2^i (no carry).
            if (((truth>>(1<<i)) ^ truth) & (mask ^ var[i])) deps |= 1u<<i;
        }
        return deps;
    }
    unsigned gate(int j, unsigned a, unsigned b) {
        // Hash-cons by chronological index and ordered *expressions*, never by support.
        // Shared subexpressions use the SAME op nibble for a given earlier gate.
        U key=(U(a)<<32)|b;
        auto [it,fresh]=cache[j].emplace(key,nodes.size());
        if (!fresh) return it->second;
        Node z;
        unsigned size=1u<<(4*(j+1));
        bool keep=j<g-1 || (g<=2 && r<=3);
        if (keep) z.value.resize(size);
        const auto &A=nodes[a].value, &B=nodes[b].value;
        assert(!A.empty() && !B.empty());
        for (unsigned t=0;t<size/16;t++) {
            TT x=A[t&(A.size()-1)], y=B[t&(B.size()-1)];
            TT m00=mask^(x|y), m01=(~x)&y, m10=x&(~y), m11=x&y;
            for (unsigned op=0;op<16;op++) {
                TT truth=((op&1)?m00:0) | ((op&2)?m01:0) |
                         ((op&4)?m10:0) | ((op&8)?m11:0);
                if (keep) z.value[t+op*(size/16)] = truth;
                z.deps |= support(truth);
            }
        }
        stats.truth_vectors += size;
        stats.nodes++;
        nodes.push_back(move(z));
        return it->second;
    }
    void direct(unsigned out, unsigned S, unsigned id) {
        // Independent scalar foldl/getD + explicit ordered agreement pairs.
        for (unsigned ops=0; ops<(1u<<(4*g));ops++) {
            bool answer[8]{};
            for (int x=0;x<n;x++) {
                bool v[maxr+maxg+1]{};
                for (int i=0;i<r;i++) v[i]=(x>>i)&1;
                for (int j=0;j<g;j++) {
                    unsigned l=ptr[2*j],h=ptr[2*j+1], end=r+j;
                    bool a=l<end?v[l]:false, b=h<end?v[h]:false;
                    v[end]=((ops>>(4*j+2*int(a)+int(b)))&1)!=0;
                }
                answer[x]=out<unsigned(last)?v[out]:false;
                const auto& tv=nodes[id].value;
                assert(answer[x] == bool((tv[ops&(tv.size()-1)]>>x)&1));
            }
            for (int x=0;x<n;x++) for (int y=0;y<n;y++) if (!((x^y)&S)) {
                assert(answer[x]==answer[y]);
                stats.direct_pairs++;
            }
            stats.direct_inputs+=n;
            stats.direct_circuits++;
        }
    }
    void finish(unsigned support_gates) {
        for (int out=0;out<=last;out++) {
            ptr[2*g]=out;
            unsigned S=support_gates|as_bit[out];
            // Independently reconstruct support by occurrence multiplicity.
            unsigned freq[maxr+maxg+1]{};
            bool dup=false,bad=false,fwd=false;
            for (int k=0;k<=2*g;k++) {
                unsigned q=ptr[k];
                if (freq[q]++) dup=true;
                if (q==unsigned(last)) bad=true;
                if (k<2*g && q>=unsigned(r+k/2) && q<unsigned(last)) fwd=true;
            }
            unsigned card=0;
            for (int i=0;i<r;i++) {
                assert(bool(S & (1u<<i)) == bool(freq[i]));
                card+=bool(freq[i]);
            }
            assert(bits(S)==card && card<=unsigned(min(r,2*g+1)));
            unsigned id=wire[out];
            // For any fixed operation tuple, moving one bit outside S never changes
            // the output. Any x,y agreeing on S are connected by such moves.
            assert((nodes[id].deps & ~S)==0);
            if (r<=3 && g<=2) direct(out,S,id);
            hi=max(hi,card);
            count++; sharp+=(card==unsigned(2*g+1));
            stats.ptr++; stats.equal_to_bound+=card==unsigned(2*g+1);
            stats.tight_capped+=card==unsigned(min(r,2*g+1));
            stats.duplicate+=dup; stats.no_inputs+=(!S);
            stats.self_or_future+=fwd; stats.out_of_range+=bad;
            stats.shadow+=nodes[id].deps!=S;
            U ops=U(1)<<(4*g);
            stats.circuits+=ops;
            stats.assignments+=ops*n;
            stats.verified_pairs+=ops*(U(1)<<(2*r-card));
        }
    }
    void run(int j=0,unsigned used=0) {
        if (j==g) {finish(used);return;}
        assert(0<=j && j<maxg && j<g);
        for (int a=0;a<=last;a++) for (int b=0;b<=last;b++) {
            ptr[2*j]=a; ptr[2*j+1]=b;
            assert(wire[r+j]==0);
            wire[r+j]=gate(j,wire[a],wire[b]);
            run(j+1, used|as_bit[a]|as_bit[b]);
            wire[r+j]=0;
        }
    }
    void check() {
        run();
        U expected=1;
        for (int j=0;j<=2*g;j++) expected*=last+1;
        U exact=1;
        for (int j=0;j<=2*g;j++) exact*=max(0,r-j);
        assert(count==expected && sharp==exact && hi==unsigned(min(r,2*g+1)));
        cout<<"R="<<r<<" g="<<g<<" syntax="<<count<<" max="<<hi
            <<" sharp="<<sharp<<" expr="<<nodes.size()-r-1<<'\n';
    }
};
static void extras() {
    for (U g=0;g<=128;g++) {
        U r=2*g+1;
        set<U> s;
        for (U j=0;j<g;j++) {s.insert(2*j);s.insert(2*j+1);}
        s.insert(2*g);
        assert(*s.rbegin()<r && s.size()==2*g+1);
        // All of these index values are a billion or more beyond any valid wire.
        U big=UINT64_MAX-g;
        set<U> mixed;
        for (auto q:{big,U(0),r,r+1,big,U(0)}) if (q<r) mixed.insert(q);
        assert(mixed.size()==1 && *mixed.begin()==0);
    }
}
int main() {
    extras();
    Stats s;
    for (int g=0;g<=maxg;g++)
        for (int r=0;r<=maxr;r++) Test(r,g,s).check();
#define LOG(field) cout<<#field<<'='<<s.field<<'\n'
    LOG(ptr); LOG(equal_to_bound); LOG(tight_capped); LOG(duplicate); LOG(no_inputs);
    LOG(out_of_range); LOG(self_or_future); LOG(shadow); LOG(nodes); LOG(truth_vectors);
    LOG(circuits); LOG(assignments); LOG(verified_pairs);
    LOG(direct_circuits); LOG(direct_inputs); LOG(direct_pairs);
    cout<<"PASS\n";
}
