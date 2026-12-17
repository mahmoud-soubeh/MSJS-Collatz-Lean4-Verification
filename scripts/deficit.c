// For odd n in [3, 2^B): iterate odd-to-odd S(x)=(3x+1)/2^v until x<n (first descent, j_A odd steps).
// D(n)=max_j log2(x_j/n) before the descent (the largest excess over the start, in bits).
// Per bit-length b: max D, max D/log2 n, max j_A, max j_A/log2 n (with the n attaining them).
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
typedef unsigned __int128 u128;
int main(int argc,char**argv){
  int B=argc>1?atoi(argv[1]):32;
  static double maxD[70],maxDr[70],maxJr[70]; static uint64_t argD[70],argDr[70],argJ[70],argJr[70]; static int maxJ[70];
  for(int b=2;b<=B;b++){
    uint64_t lo=1ULL<<(b-1), hi=1ULL<<b; if(lo<3) lo=3;
    double mD=0,mDr=0,mJr=0; uint64_t aD=0,aDr=0,aJ=0,aJr=0; int mJ=0;
    #pragma omp parallel
    {
      double lD=0,lDr=0,lJr=0; uint64_t laD=0,laDr=0,laJ=0,laJr=0; int lJ=0;
      #pragma omp for schedule(static,1<<16) nowait
      for(uint64_t n=lo|1;n<hi;n+=2){
        u128 x=n; int j=0; double best=0;
        while(x>=n){
          if(j>0){ double r=(double)x/(double)n; double d=log2(r); if(d>best)best=d; }
          x=3*x+1; { uint64_t lw=(uint64_t)x; if(lw==0){x>>=64;lw=(uint64_t)x;} x>>=__builtin_ctzll(lw); }
          j++;
          if(j>100000)break;
        }
        double lg=log2((double)n);
        if(best>lD){lD=best;laD=n;}
        if(best/lg>lDr){lDr=best/lg;laDr=n;}
        if(j>lJ){lJ=j;laJ=n;}
        if(j/lg>lJr){lJr=j/lg;laJr=n;}
      }
      #pragma omp critical
      { if(lD>mD){mD=lD;aD=laD;} if(lDr>mDr){mDr=lDr;aDr=laDr;} if(lJ>mJ){mJ=lJ;aJ=laJ;} if(lJr>mJr){mJr=lJr;aJr=laJr;} }
    }
    printf("b=%2d  maxD=%.2f bits (n=%llu)  maxD/log2n=%.3f (n=%llu)  max j_A=%d (n=%llu)  max j_A/log2n=%.3f (n=%llu)\n",
      b,mD,(unsigned long long)aD,mDr,(unsigned long long)aDr,mJ,(unsigned long long)aJ,mJr,(unsigned long long)aJr);
    fflush(stdout);
  }
}
