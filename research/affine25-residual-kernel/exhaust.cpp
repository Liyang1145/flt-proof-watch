#include <bit>
#include <cstdint>
#include <cstdio>
#include <cassert>
static constexpr uint32_t M[] = {34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688};
static constexpr int Z[] = {7,8,9,11,14,18};
static constexpr uint32_t AC=(1u<<2)|(1u<<4)|(1u<<7)|(1u<<8)|(1u<<12)|(1u<<19)|(1u<<23)|(1u<<24)|(1u<<28);
static constexpr uint32_t AR=1u|2u|(1u<<5)|(1u<<6)|(1u<<13)|(1u<<23);
static constexpr uint32_t ALL=(1u<<30)-1;
static uint32_t B[6],BC[6],witness[6];
static int maxima[6];
static uint64_t allowed,visited;
void scan(int i,uint32_t S,uint32_t C,int n){
    if(i==25){
      ++visited;
      if(C&(1u<<22))return;
      ++allowed;
      for(int j=0;j<6;++j){
        int area=n*std::popcount(C)-std::popcount(S&AR)*std::popcount(C&AC)-std::popcount(S&B[j])*std::popcount(C&BC[j]);
        assert(area>=0&&area<=52);
        if(area>maxima[j]){maxima[j]=area;witness[j]=S;}
      }
      return;
    }
    scan(i+1,S,C,n);
    if(i!=10&&i!=19)scan(i+1,S|(1u<<i),C&~M[i],n+1);
}
int main(){
  for(int j=0;j<6;++j){B[j]=(1u<<2)|(1u<<Z[j]);BC[j]=ALL&~(M[2]|M[Z[j]]);}
  scan(0,0,ALL,0);
  printf("%llu visited; %llu eligible; %llu bounds\n",(unsigned long long)visited,(unsigned long long)allowed,(unsigned long long)(6*allowed));
  for(int j=0;j<6;++j){
    printf("B=(2,%d) maximum=%d at rows",Z[j],maxima[j]);
    for(int i=0;i<25;++i) if(witness[j]&(1u<<i)) printf(" %d",i);
    puts("");
  }
}
