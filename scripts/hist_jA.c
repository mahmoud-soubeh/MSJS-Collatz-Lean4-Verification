// histogram of j_A for odd n in [2^(b-1),2^b), b given; prints counts N(j_A>j) for selected j
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
int main(int argc,char**argv){
  int b=atoi(argv[1]); uint64_t lo=1ULL<<(b-1),hi=1ULL<<b; static uint64_t H[4000];
  #pragma omp parallel
  { static __thread uint64_t h[4000];
    #pragma omp for schedule(static,1<<16) nowait
    for(uint64_t n=lo|1;n<hi;n+=2){ u128 x=n;int j=0;
      while(x>=n){x=3*x+1;uint64_t lw=(uint64_t)x;if(lw==0){x>>=64;lw=(uint64_t)x;}x>>=__builtin_ctzll(lw);j++;}
      if(j<4000)h[j]++; }
    #pragma omp critical
    for(int i=0;i<4000;i++)H[i]+=h[i];
  }
  uint64_t tot=0;for(int i=0;i<4000;i++)tot+=H[i];
  printf("b=%d total odd n=%llu\n",b,(unsigned long long)tot);
  int js[]={5,10,20,30,40,60,80,100,120,150,200,250};
  for(int k=0;k<12;k++){uint64_t s=0;for(int i=js[k]+1;i<4000;i++)s+=H[i];printf("j=%d N(j_A>j)=%llu\n",js[k],(unsigned long long)s);}
}
