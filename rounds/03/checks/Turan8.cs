// SPDX-License-Identifier: MIT
using System;
using System.Numerics;
using System.Collections.Generic;
// Minimize a*f+b*q on eight points. Every 4-set needs either an internal triple (f) or payment (q).
// Split into six + two, quotient the first six by renaming them.
public static class Turan8 {
 static int Pop(int n)=>BitOperations.PopCount((uint)n);
 static int[] sets(int k,int n=6) {
   var r=new List<int>();for(int s=0;s<(1<<n);s++)if(Pop(s)==k)r.Add(s);return r.ToArray();
 }
 static int link(int[] family,int f,bool lower=true){
  int r=0;
  for(int j=0;j<family.Length;j++)if((family[j]&f)==(lower?f:family[j]))r|=1<<j;
  return r;
 }
 static int[] subsets(int[] net){
   int[] r=new int[1<<net.Length];
   for(int i=1;i<r.Length;i++)r[i]=r[i&(i-1)]|net[BitOperations.TrailingZeroCount((uint)i)];
   return r;
 }
 static int[] p=sets(2),t=sets(3),q=sets(4);
 static int[] stars=Array.ConvertAll(sets(1),i=>link(p,i));
 static int[] masks=subsets(Array.ConvertAll(p,e=>link(t,e)));
 static List<(int,int,int)> reps(){
   var r=new List<(int,int,int)>();var swaps=new List<int[]>();var seen=new bool[1<<20];
   for(int u=0;u<5;u++){
     int[] a=new int[20];
     for(int i=0;i<20;i++){
       int v=t[i];if(Pop(v&(3<<u))==1)v^=3<<u;
       a[i]=1<<Array.IndexOf(t,v);
     }swaps.Add(a);
   }
   for(int h=0;h<1<<20;h++){
    if(seen[h]||Pop(h)>6)continue;
    int hits=0;for(int w=0;w<20;w++)if((h>>w&1)!=0)hits|=link(q,t[w]);
    r.Add((h,Pop(h),15-Pop(hits)));
    var bfs=new Queue<int>();bfs.Enqueue(h);seen[h]=true;
    while(bfs.Count>0){
     int g=bfs.Dequeue();
     foreach(int[] a in swaps){
       int z=0;
       for(int w=g;w!=0;w&=w-1)z|=a[BitOperations.TrailingZeroCount((uint)w)];
       if(!seen[z]){seen[z]=true;bfs.Enqueue(z);}
     }
    }
   }
   return r;
 }
 static List<(int,int,int)> bases=reps();
 public static int Min(int a,int b){
  int n=1<<15;int[] g=new int[n],d=new int[n];
  int best=20*a;
  foreach(var (A,count,holes) in bases){
    int init=a*count+b*holes;
    if(init>=best)continue;
    int local=100000;
    for(int u=0;u<n;u++){
     g[u]=d[u]=a*Pop(u)+b*(20-Pop(A|masks[u]));local=Math.Min(local,g[u]);
    }
    if(init+2*local>=best)continue;
    // For any prescribed T, compute min_C g(C)+b*|T minus C|.
    for(int step=1;step<n;step*=2){
     for(int u=0;u<n;u+=step*2)for(int v=u;v<u+step;v++){
      int x=d[v],y=d[v+step];d[v]=Math.Min(x,y);d[v+step]=Math.Min(x+b,y);
     }
    }
    // Each selected triple {i,6,7} lets us forget the star at i.
    for(int u=0;u<n;u++){
     foreach(int S in stars)d[u]=Math.Min(d[u],a+d[u&~S]);
     best=Math.Min(best,init+g[(n-1)^u]+d[u]);
    }
  }
  return best;
 }
 public static void Run(){
  Console.WriteLine($"representatives={bases.Count}");
  foreach(var (a,b) in new (int,int)[]{(1,1),(3,2),(5,3),(7,4),(9,5),(2,1),(7,3),(5,2),(3,1),(4,1)})Console.WriteLine($"{a}f+{b}q >= {Min(a,b)}");
 }
}
