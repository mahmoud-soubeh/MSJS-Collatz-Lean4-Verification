// Record stopping times (steps to 1) for the 3n+1 map for all n <= N, using a cache for n <= 2^31 and OpenMP above.
// usage: ./records3 LOG2N   (N=2^LOG2N). Prints first-occurrence records.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <omp.h>
#define CACHE (1ULL<<31)
int main(int argc,char**argv){
  int lg=atoi(argv[1]); uint64_t N=1ULL<<lg;
  uint64_t cm=N<CACHE?N:CACHE;
  uint16_t *st=malloc((cm+1)*sizeof(uint16_t)); st[1]=0;
  uint32_t bestS=0;
  for(uint64_t n=2;n<=cm;n++){
    uint64_t m=n;uint32_t c=0;
    while(m>=n){ m=(m&1)?3*m+1:m>>1; c++; }
    st[n]=c+st[m];
    if(st[n]>bestS){bestS=st[n];printf("STEPS n=%llu steps=%u\n",(unsigned long long)n,bestS);}
  }
  fflush(stdout);
  if(N>cm){
    uint64_t B=1ULL<<24, nb=(N-cm+B-1)/B;
    uint32_t *bs=malloc(nb*4); uint64_t *bn=malloc(nb*8);
    #pragma omp parallel for schedule(dynamic,1)
    for(uint64_t b=0;b<nb;b++){
      uint64_t lo=cm+1+b*B, hi=lo+B-1; if(hi>N)hi=N;
      uint32_t best=0;uint64_t bnn=0;
      for(uint64_t n=lo;n<=hi;n++){
        uint64_t m=n;uint32_t c=0;
        while(m>cm){ m=(m&1)?3*m+1:m>>1; c++; }
        uint32_t s=c+st[m];
        if(s>best){best=s;bnn=n;}
      }
      bs[b]=best;bn[b]=bnn;
    }
    for(uint64_t b=0;b<nb;b++) if(bs[b]>bestS){
      // need exact first occurrence inside block with steps>bestS: rescan this block
      uint64_t lo=cm+1+b*B, hi=lo+B-1; if(hi>N)hi=N;
      for(uint64_t n=lo;n<=hi;n++){
        uint64_t m=n;uint32_t c=0;
        while(m>cm){ m=(m&1)?3*m+1:m>>1; c++; }
        uint32_t s=c+st[m];
        if(s>bestS){bestS=s;printf("STEPS n=%llu steps=%u\n",(unsigned long long)n,bestS);}
      }
    }
  }
  printf("DONE N=2^%d\n",lg);return 0;}
