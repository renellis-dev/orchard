// SPDX-License-Identifier: MIT
using System;
using System.IO;
using System.Collections.Generic;
using System.Numerics;
using System.Threading.Tasks;
// Different variable order, no corner quotient, sorted corner labels X<Y<=0<Z.
// Each level carries occupied labels only. Precompute the valid extensions
// of relative potential pairs for an antiparallel pair of edges.
public class Recensus {
 int[][] col={new int[6],new int[6],new int[6]};
 List<string> results=new List<string>();
 static ulong rev(ulong a) {
    a=(a>>1&0x5555555555555555UL)|((a&0x5555555555555555UL)<<1);
    a=(a>>2&0x3333333333333333UL)|((a&0x3333333333333333UL)<<2);
    a=(a>>4&0x0f0f0f0f0f0f0f0fUL)|((a&0x0f0f0f0f0f0f0f0fUL)<<4);
    a=(a>>8&0x00ff00ff00ff00ffUL)|((a&0x00ff00ff00ff00ffUL)<<8);
    a=(a>>16&0x0000ffff0000ffffUL)|((a&0x0000ffff0000ffffUL)<<16);
    return ((a>>32)|(a<<32))>>1;
 }
 static ulong fit(ulong free,int t) {return t>=0? free<<t:free>>(-t);}
 static int[] order={0,2,1,1,2,0,0,1,2,1,0,2,2,1,0};
 int[] sizes={1,1,1};
 void Walk(int pos,ulong free) {
   if(pos==15){
     if(free!=0)throw new Exception();
     results.Add("["+string.Join(",",col[0])+","+string.Join(",",col[1])+","+string.Join(",",col[2])+"]");
     return;
   }
   int f=order[pos],prev=(f+2)%3,next=(f+1)%3;
   int j=sizes[f],l=Math.Min(6-j,sizes[prev]),r=Math.Min(6-j,sizes[next]);
   int[] b=col[prev], c=col[next];
   int offset=b[0];
   // indexed by b[0]-x+31
   ulong mask=free;ulong back=rev(free);
   for(int t=1;t<l;t++)mask &= fit(free,offset-b[t]);
   for(int t=0;t<r;t++)mask &= fit(back,offset-c[t]);
   sizes[f]++;
   for(;mask!=0;mask&=mask-1) {
      int x=offset+31-BitOperations.TrailingZeroCount(mask);
      ulong edges=0;
      for(int t=0;t<l;t++)edges|=1UL<<(31+b[t]-x);
      for(int t=0;t<r;t++)edges|=1UL<<(31+x-c[t]);
      if(BitOperations.PopCount(edges)!=l+r)continue;
      col[f][j]=x;
      Walk(pos+1,free-edges);
   }
   sizes[f]--;
 }
 public static void Run(string path,int threads) {
  var work=new List<int>();
  for(int z=1;z<=31;z++)for(int u=0;2*u<z;u++)work.Add(100*z+u);
  Parallel.ForEach(work,new ParallelOptions{MaxDegreeOfParallelism=threads},key=>{
    int z=key/100,u=key%100;
    string file=Path.Combine(path,z+"-"+u+".txt");if(File.Exists(file))return;
    Recensus e=new Recensus();e.col[1][0]=z-u;e.col[2][0]=z;
    e.Walk(0,0x7fffffffffffffffUL-(1UL<<(31+u-z))-(1UL<<(31-u))-(1UL<<(31+z)));
    File.WriteAllLines(file,e.results);
  });
 }
}
