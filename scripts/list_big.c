#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
int main(int argc,char**argv){
  int b=atoi(argv[1]); int J=atoi(argv[2]); uint64_t lo=1ULL<<(b-1),hi=1ULL<<b;
  #pragma omp parallel for schedule(static,1<<16)
  for(uint64_t n=lo|1;n<hi;n+=2){ u128 x=n;int j=0;
    while(x>=n){x=3*x+1;uint64_t lw=(uint64_t)x;if(lw==0){x>>=64;lw=(uint64_t)x;}x>>=__builtin_ctzll(lw);j++;}
    if(j>J){
      #pragma omp critical
      printf("%llu %d\n",(unsigned long long)n,j);} }
}
