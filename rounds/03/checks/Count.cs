// SPDX-License-Identifier: MIT
using System;
using System.IO;
using System.Collections.Generic;
using System.Text.Json;
using System.Numerics;
using System.Threading.Tasks;
// Order 6, label range -31..31. Each C# long mask has 63 usable bits.
// Store free labels both forwards and backwards. A possible potential x is
// indexed by bit x+31-z, z the adjacent family's first potential.
public class Count6 {
 const ulong All=(1UL<<63)-1;
 int[] v = new int[18];
 long nodes, count;
 int[] first;
 static ulong shift(ulong a,int delta) {
    return delta>=0?a>>delta:a<<(-delta);
 }
 void Visit(int level,ulong plus,ulong minus) {
   nodes++;
   if(level==18){
     count+=8; // three independent swaps, all pairs have different values
     if(first==null)first=(int[])v.Clone();return;
   }
   int j=level/3,f=level%3,g=(f+1)%3,h=(f+2)%3;
   int p=Math.Min(6-j,j+(g<f?1:0)),q=Math.Min(6-j,j+(h<f?1:0));
   int z=v[g];
   ulong ok=plus & shift(minus,z-v[h]);
   for(int s=1;s<p&&ok!=0;++s)ok &= shift(plus,z-v[g+3*s]);
   for(int s=1;s<q&&ok!=0;++s)ok &= shift(minus,z-v[h+3*s]);
   while(ok!=0) {
     int a=BitOperations.TrailingZeroCount(ok)+z; // x+31
     ok&=ok-1;
     if(j==5 && 2*(a-31)>=v[g]+v[h]) continue;
     ulong use=0;
     for(int s=0;s<p;s++)use |= 1UL<<(a-v[g+3*s]);
     for(int s=0;s<q;s++)use |= 1UL<<(62-a+v[h+3*s]);
     if(BitOperations.PopCount(use)!=p+q)continue;
     ulong rev=0;
     for(int s=0;s<p;s++)rev |= 1UL<<(62-a+v[g+3*s]);
     for(int s=0;s<q;s++)rev |= 1UL<<(a-v[h+3*s]);
     v[level]=a-31;Visit(level+1,plus^use,minus^rev);
   }
 }
 public static void Run(string dir,int lo,int hi,int parallel) {
   List<(int,int)> keys=new List<(int,int)>();
   for(int t=hi;t>=lo;t--)for(int b=0;b*2<t;b++)keys.Add((t,b));
   Parallel.ForEach(keys,new ParallelOptions { MaxDegreeOfParallelism=parallel },key=>{
     int t=key.Item1,b=key.Item2;
     string file=Path.Combine(dir,t+"-"+b+".json");if(File.Exists(file))return;
     Count6 q=new Count6();q.v[1]=b;q.v[2]=t;
     var sw=System.Diagnostics.Stopwatch.StartNew();
     q.Visit(3,All^((1UL<<(31-b))|(1UL<<(31+b-t))|(1UL<<(31+t))),
              All^((1UL<<(31+b))|(1UL<<(31+t-b))|(1UL<<(31-t))));
     var rec=new {t,b,q.count,q.nodes,seconds=sw.Elapsed.TotalSeconds,q.first};
     File.WriteAllText(file,JsonSerializer.Serialize(rec));
   });
 }
}
