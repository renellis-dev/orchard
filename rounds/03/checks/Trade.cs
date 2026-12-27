// SPDX-License-Identifier: MIT
using System;
using System.IO;
using System.Text.Json;
using System.Collections.Generic;
using System.Numerics;
// Select outside points in order; old points have indices 0..73.
// An outsider forces one deletion per old secant, and forces all old points
// on any line it shares with a previously selected outsider.
public class Trade {
 readonly record struct Cost(UInt128 force, UInt128[] hits);
 UInt128[][] blockers;
 UInt128[,] extra;
 int[,] line;
 bool[] saturated;
 int[] stack;
 int[][] list;
 Cost[][] data;
 long[] visits;
 int bound, goal;
 int[] proof;string maskOut;
 Cost Price(int id,UInt128 gone,int level) {
    UInt128 force=0;
    for(int u=0;u<level;u++) {
      int b=stack[u];
      if(line[b,id]!=0 && saturated[line[b,id]])return new Cost(0,null);
      force|=extra[b,id];
    }
    force&=~gone;
    return new Cost(force,blockers[id]);
 }
 int Need(Cost c,UInt128 gone,int max){
    if(c.hits==null)return 99;
    int n=(int)UInt128.PopCount(c.force);
    gone|=c.force;
    foreach(UInt128 pair in c.hits)if((pair&gone)==0&&++n>max)break;
    return n;
 }
 bool Extend(int l,int n,int start,UInt128 gone,int left,UInt128[] hits,int j) {
   while(j<hits.Length){
     UInt128 mask=hits[j++];
     if((gone&mask)!=0)continue;
     if(left==0)return false;
     UInt128 a=mask & (0-mask);
     if(Extend(l,n,start,gone|a,left-1,hits,j))return true;
     gone|=(mask^a);left--;
   }
   if(l+1==goal){
     maskOut=gone.ToString();proof=(int[])stack.Clone();return true;
   }
   int len=0;
   for(int i=start;i<n;i++){
     int v=list[l][i];
     Cost c=Price(v,gone,l+1);
     if(Need(c,gone,left)<=left) {
       list[l+1][len]=v;data[l+1][len++]=c;
     } else if(len+n-i-1<goal-l-1)return false;
   }
   return Search(l+1,len,gone,left);
 }
 bool Search(int level,int n,UInt128 gone,int left) {
    visits[level]++;
    for(int j=0;j<=n-(goal-level);j++){
      int id=list[level][j];stack[level]=id;
      Cost c=data[level][j];
      for(int k=0;k<level;k++)saturated[line[stack[k],id]]=true;
      if(Extend(level,n,j+1,gone|c.force,left-(int)UInt128.PopCount(c.force),c.hits,0))return true;
      for(int k=0;k<level;k++)saturated[line[stack[k],id]]=false;
    }
    return false;
 }
 public static void Run(string path,int min,int max,int change,string dest) {
   using var log=new StreamWriter(dest,false);
   int[][] lines=JsonSerializer.Deserialize<int[][]>(File.ReadAllText(path));
   Trade e=new Trade(); e.extra=new UInt128[343,343];e.line=new int[343,343];e.saturated=new bool[lines.Length+1];
   var B=new List<UInt128>[343];
   for(int i=74;i<343;i++) B[i]=new List<UInt128>();
   for(int k=0;k<lines.Length;k++){
     UInt128 m=0;
     foreach(int i in lines[k])if(i<74)m|=(UInt128)1<<i;
     foreach(int i in lines[k])if(i>=74) {
       if(UInt128.PopCount(m)==2)B[i].Add(m);
       foreach(int j in lines[k])if(j>=74&&j!=i) {e.extra[i,j]=m;e.line[i,j]=k+1;}
     }
   }
   e.blockers=new UInt128[343][];
   for(int i=74;i<343;i++)e.blockers[i]=B[i].ToArray();
   for(int r=min;r<=max;r++){
    e.bound=r;e.goal=r+change;
    e.visits=new long[e.goal];e.stack=new int[e.goal];e.list=new int[e.goal][];e.data=new Cost[e.goal][];
    for(int i=0;i<e.goal;i++){e.list[i]=new int[269];e.data[i]=new Cost[269];}
    int n=0;
    for(int t=r;t>=0;t--)for(int i=74;i<343;i++)if(B[i].Count==t){
      e.list[0][n]=i;e.data[0][n++]=new Cost(0,e.blockers[i]);
    }
    var sw=System.Diagnostics.Stopwatch.StartNew();
    bool hit=e.Search(0,n,0,r);
    log.WriteLine(JsonSerializer.Serialize(new {r,change,hit,e.visits,e.proof,e.maskOut,seconds=sw.Elapsed.TotalSeconds}));
    log.Flush(); Console.WriteLine($"size {r}, {sw.Elapsed.TotalSeconds:F3}s, found={hit}");
    if(hit)break;
   }
 }
}
