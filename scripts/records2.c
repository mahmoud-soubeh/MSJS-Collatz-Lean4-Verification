// Records for the 3n+1 map. usage: ./records2 N withpeak(0/1). Steps = steps to 1. 64-bit safe for N<2^40/ratio.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
  uint64_t N=strtoull(argv[1],0,10); int wp=argc>2?atoi(argv[2]):0;
  uint16_t *st=malloc((N+1)*sizeof(uint16_t));
  uint64_t *pk=wp?malloc((N+1)*sizeof(uint64_t)):0;
  if(!st||(wp&&!pk)){printf("alloc fail\n");return 1;}
  st[1]=0; if(wp)pk[1]=1;
  uint32_t bestS=0; uint64_t bestP=0;
  for(uint64_t n=2;n<=N;n++){
    uint64_t m=n,mx=n;uint32_t c=0;
    while(m>=n){ m=(m&1)?3*m+1:m>>1; c++; if(m>mx)mx=m; }
    st[n]=c+st[m];
    uint64_t p=0; if(wp){p=pk[m]>mx?pk[m]:mx; pk[n]=p;}
    if(st[n]>bestS){bestS=st[n];printf("STEPS n=%llu steps=%u\n",(unsigned long long)n,bestS);fflush(stdout);}
    if(wp&&p>bestP){bestP=p;printf("PEAK n=%llu peak=%llu steps=%u\n",(unsigned long long)n,(unsigned long long)p,st[n]);fflush(stdout);}
  }
  printf("DONE N=%llu\n",(unsigned long long)N);return 0;}
