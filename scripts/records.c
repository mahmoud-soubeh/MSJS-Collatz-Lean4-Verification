// Record holders for the 3n+1 map: (a) total stopping time (steps to 1), (b) highest peak, first occurrences.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
int main(int argc,char**argv){
  uint64_t N=argc>1?strtoull(argv[1],0,10):100000000ULL;
  uint16_t *st=malloc((N+1)*sizeof(uint16_t));
  uint64_t *pk=malloc((N+1)*sizeof(uint64_t));
  st[1]=0;pk[1]=1;
  uint32_t bestS=0; uint64_t bestP=0;
  for(uint64_t n=2;n<=N;n++){
    uint64_t m=n,mx=n;uint32_t c=0;
    while(m>=n){ m=(m&1)?3*m+1:m>>1; c++; if(m>mx)mx=m; }
    st[n]=c+st[m]; uint64_t p=pk[m]>mx?pk[m]:mx; pk[n]=p;
    if(st[n]>bestS){bestS=st[n];printf("STEPS n=%llu steps=%u peak=%llu\n",(unsigned long long)n,bestS,(unsigned long long)p);}
    if(p>bestP){bestP=p;printf("PEAK  n=%llu peak=%llu steps=%u ratio=%.2f\n",(unsigned long long)n,(unsigned long long)p,st[n],(double)p/n);}
  }
  return 0;}
