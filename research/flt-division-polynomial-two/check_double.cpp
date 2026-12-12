// c++ -O3 -std=c++17 -Wall -Wextra -pedantic check_double.cpp -o check_double && ./check_double
// Exhaustive arithmetic in F_p: no floating point, no polynomial/resultant libraries.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <utility>

template<std::size_t N> using Poly = std::array<int,N>; // ascending; padding is meaningful

template<int p> int mod(std::int64_t x) {
    int r = int(x % p);
    return r < 0 ? r + p : r;
}
template<int p> int inv(int x) {
    // All nonzero residues must be units. No inverse is used for zero.
    static const auto table = [] {
        std::array<int,p> t{};
        for (int x=1; x<p; ++x) {
            for (int y=1; y<p; ++y) if (x*y%p == 1) t[x] = y;
            if (!t[x]) std::abort();
        }
        return t;
    }();
    if (x <= 0 || x >= p) std::abort();
    return table[x];
}

template<int p, std::size_t A, std::size_t B>
int resultant(const Poly<A>& f, const Poly<B>& g) {
    constexpr int m = A-1, n = B-1, size = m+n;
    int mat[size][size] = {};
    // Sylvester matrix for the *specified* degrees m,n, even for g = 0.
    for (int i=0; i<n; ++i) for (int j=0; j<=m; ++j) mat[i][i+j] = f[m-j];
    for (int i=0; i<m; ++i) for (int j=0; j<=n; ++j) mat[n+i][i+j] = g[n-j];
    int det = 1;
    for (int k=0; k<size; ++k) {
        int pivot=k;
        while (pivot<size && !mat[pivot][k]) ++pivot;
        if (pivot==size) return 0;
        if (pivot!=k) {
            std::swap(mat[pivot],mat[k]);
            det = mod<p>(-det);
        }
        det = mod<p>(det*mat[k][k]);
        int c = inv<p>(mat[k][k]);
        for (int i=k+1; i<size; ++i) if (mat[i][k]) {
            int q = mod<p>(mat[i][k]*c);
            for (int j=k+1; j<size; ++j) mat[i][j] = mod<p>(mat[i][j]-q*mat[k][j]);
        }
    }
    return det;
}

int degree(const Poly<5>& f) {
    for (int i=4; i>=0; --i) if (f[i]) return i;
    return -1;
}
template<int p> int gcd_degree(Poly<5> f, Poly<5> g) {
    // Independent Euclidean algorithm, with *actual* rather than padded degrees.
    while (degree(g)>=0) {
        const int n=degree(g), t=inv<p>(g[n]);
        for (int k=degree(f); k>=n; --k) {
            int q=mod<p>(f[k]*t);
            for (int j=0; j<=n; ++j) f[k-n+j]=mod<p>(f[k-n+j]-q*g[j]);
        }
        std::swap(f,g);
    }
    return degree(f);
}

template<int p> std::int64_t check() {
    std::int64_t unit=0, quad=0, cubic=0, quartic=0, count=0;
    std::array<std::int64_t,5> gdeg{}; // degree -1 (zero polynomial), 0, 1, 2, 3
    for (int a1=0; a1<p; ++a1) for (int a2=0; a2<p; ++a2)
    for (int a3=0; a3<p; ++a3) for (int a4=0; a4<p; ++a4)
    for (int a6=0; a6<p; ++a6) {
        auto require = [&](bool ok, const char* what) {
            if (!ok) {
                std::cerr << "Failed: " << what << " p=" << p << " (a1,a2,a3,a4,a6)=("
                          << a1 << ',' << a2 << ',' << a3 << ',' << a4 << ',' << a6 << ")\n";
                std::exit(1);
            }
        };
        const int b2=mod<p>(a1*a1+4*a2), b4=mod<p>(2*a4+a1*a3), b6=mod<p>(a3*a3+4*a6);
        const int b8=mod<p>(a1*a1*a6+4*a2*a6-a1*a3*a4+a2*a3*a3-a4*a4);
        const int delta=mod<p>(-b2*b2*b8-8*b4*b4*b4-27*b6*b6+9*b2*b4*b6);
        const Poly<5> f{mod<p>(-b8),mod<p>(-2*b6),mod<p>(-b4),0,1};
        const Poly<4> g{b6,mod<p>(2*b4),b2,mod<p>(4)};
        const Poly<3> h{b4,b2,mod<p>(6)};
        const Poly<5> ext{g[0],g[1],g[2],g[3],0};
        const int gd=degree(ext), d=gcd_degree<p>(f,ext);
        require(resultant<p>(f,g)==mod<p>(delta*delta),"Res(f,g;4,3) != delta^2");
        require((d==0)==(delta!=0),"gcd unit iff delta nonzero");
        require(resultant<p>(g,h)==mod<p>(-8*delta),"Res(g,h;3,2) != -8 delta");
        // Compare polynomials coefficientwise, not by evaluating at field elements.
        // r=X^3+a2 X^2+a4 X+a6, w=a1 X+a3. The tangent formula gives
        // f=r'^2+a1 w r'-a1^2 r-(2 X+a2)g, g=4r+w^2. Check 4f=h^2-(8X+b2)g too.
        const Poly<5> r{a6,a4,a2,1,0}, w{a3,a1,0,0,0}, dr{a4,2*a2,3,0,0}, he{h[0],h[1],h[2],0,0};
        for (int i=0; i<=4; ++i) {
            int fi=-a1*a1*r[i]-a2*ext[i]-(i ? 2*ext[i-1]:0);
            int gi=4*r[i], aux=-b2*ext[i]-(i ? 8*ext[i-1]:0);
            for (int j=0; j<=i; ++j) {
                fi+=(dr[j]+a1*w[j])*dr[i-j];
                gi+=w[j]*w[i-j];
                aux+=he[j]*he[i-j];
            }
            require(mod<p>(fi)==f[i] && mod<p>(gi)==ext[i],"tangent formula");
            require(mod<p>(aux-4*f[i])==0,"4 f != h^2 - (8X+b2)g");
        }
        if constexpr (p==2) {
            require(gd==(a1 ? 2 : a3 ? 0:-1),"characteristic 2 degree drop");
            require(delta==(a1 ? mod<p>(a3*a3*a3*a3+b4*a3*a3+b8):a3),"characteristic 2 delta");
            require(d==(delta ? 0 : a1 ? 2:4),"characteristic 2 gcd degree");
        } else {
            require(gd==3,"odd characteristic degree");
            if constexpr (p==3) {
                if (b2) {
                    int root=mod<p>(-b4*inv<p>(b2));
                    int value=mod<p>(((root+b2)*root-b4)*root+b6);
                    require(delta==mod<p>(-b2*b2*b2*value),"characteristic 3 critical value");
                } else require(delta==mod<p>(b4*b4*b4),"characteristic 3 constant derivative");
                require(d==(delta ? 0 : b2 ? 2:3),"characteristic 3 gcd degree");
            }
        }
        ++count; ++gdeg[gd+1];
        if (!d) ++unit; else if (d==2) ++quad; else if (d==3) ++cubic; else if (d==4) ++quartic;
        else require(false,"unexpected gcd degree");
    }
    constexpr std::int64_t p3=1LL*p*p*p, p4=p3*p, p5=p4*p;
    if (count!=p5 || unit!=p5-p4 || quad!=p4-p3 || cubic!=(p==2 ? 0:p3) ||
        quartic!=(p==2 ? p3:0)) {
        std::cerr << "Unexpected case counts at p=" << p << '\n';
        std::exit(1);
    }
    std::cout << p << ',' << count << ',' << unit << ',' << quad << ',' << cubic << ',' << quartic;
    for (auto n:gdeg) std::cout << ',' << n;
    std::cout << std::endl;
    return count;
}
int main() {
    std::cout << "p,cases,gcd_unit,gcd_deg2,gcd_deg3,gcd_deg4,g_zero,g_deg0,g_deg1,g_deg2,g_deg3\n";
    std::int64_t total=0;
    total+=check<2>(); total+=check<3>(); total+=check<5>(); total+=check<7>();
    total+=check<11>(); total+=check<13>(); total+=check<17>(); total+=check<19>(); total+=check<23>();
    std::cerr << "PASS: " << total << " exhaustive cases\n";
}
