#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
int main(int argc,char**argv){
  int b=atoi(argv[1]); int j0=atoi(argv[2]),j1=atoi(argv[3]); uint64_t lo=1ULL<<(b-1),hi=1ULL<<b; static uint64_t H[4000];
  #pragma omp parallel
  { static __thread uint64_t h[4000];
    #pragma omp for schedule(static,1<<16) nowait
    for(uint64_t n=lo|1;n<hi;n+=2){ u128 x=n;int j=0;
      while(x>=n){x=3*x+1;uint64_t lw=(uint64_t)x;if(lw==0){x>>=64;lw=(uint64_t)x;}x>>=__builtin_ctzll(lw);j++;}
      if(j<4000)h[j]++; }
    #pragma omp critical
    for(int i=0;i<4000;i++)H[i]+=h[i];
  }
  for(int j=j0;j<=j1;j++)printf("%d %d %llu\n",b,j,(unsigned long long)H[j]);
}
