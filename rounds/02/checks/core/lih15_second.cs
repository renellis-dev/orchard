// A second, self-contained enumeration for Orchard's LiH deletion bound.
// C# 10, .NET 8 or later. No profile files or inputs from solver 1.
// ABCD in little-endian order. Pairs 01, 02, 03, 12, 13, 23.
using System;
using System.Linq;
using System.Collections.Generic;
using System.Numerics;
using System.Threading.Tasks;
using System.Diagnostics;
using System.IO;
using System.Runtime.CompilerServices;
namespace OrchardVerify {
public sealed class Sweep {
    readonly struct Set {
        public readonly ulong a,b,c,d;
        public Set(ulong w,ulong x,ulong y,ulong z){a=w;b=x;c=y;d=z;}
        public static Set E(int i){
            ulong u=1UL<<(i%64);
            return new Set(i<64?u:0,i/64==1?u:0,i/64==2?u:0,i/64==3?u:0);
        }
        public bool empty => (a|b|c|d)==0;
        public int size => BitOperations.PopCount(a)+BitOperations.PopCount(b)+BitOperations.PopCount(c)+BitOperations.PopCount(d);
        public static Set operator |(Set p,Set q)=>new Set(p.a|q.a,p.b|q.b,p.c|q.c,p.d|q.d);
        public static Set operator &(Set p,Set q)=>new Set(p.a&q.a,p.b&q.b,p.c&q.c,p.d&q.d);
        public static Set operator -(Set p,Set q)=>new Set(p.a&~q.a,p.b&~q.b,p.c&~q.c,p.d&~q.d);
        public ulong Word(int i)=>i==0?a:i==1?b:i==2?c:d;
    }
    // Symbols 0..23 are permutations. 24..41 correspond to signed split equations.
    static int[][] P;
    static int[] pairMask=new int[42],images=new int[42];
    static int[][][] perms=new int[24][][];
    static Set[] grid=new Set[4320],wrong=new Set[96];
    const int K=0,L=576,M=1152,H=1728;
    static int block(int x,int s)=>x==0||x==s?0:1;
    static int inner(int x,int s)=>x==0||(x!=s&&x==(s==1?2:1))?0:1;
    static int split(int s,int u,int v)=>block(u,1+(s-24)/6)^block(v,1+((s-24)/2)%3)^(s&1);
    static int addr(int a,int b,int c,int d)=>a+4*b+16*c+64*d;
    static int id(int p,int q)=>p<24?24*p+q:H+8*(18*(p-24)+q-24);
    static void init(){
        var vals=Enumerable.Range(0,4);
        P=(from i in vals from j in vals from a in vals from b in vals
           where i!=j&&i!=a&&i!=b&&j!=a&&j!=b&&a!=b select new[]{i,j,a,b}).ToArray();
        int[] A={0,0,0,1,1,2},B={1,2,3,2,3,3};
        for(int z=0;z<256;z++){
            var x=vals.Select(i=>(z>>(2*i))&3).ToArray();
            for(int e=0;e<6;e++)foreach(int i in vals)foreach(int j in vals)
                if((x[A[e]]==i)!=(x[B[e]]==j))wrong[16*e+4*i+j]|=Set.E(z);
        }
        for(int p=0;p<42;p++)foreach(int u in vals)foreach(int v in vals)
            if(p<24?P[p][u]==v:split(p,u,v)==0)pairMask[p]|=1<<(u+4*v);
        for(int p=0;p<42;p++)for(int q=24;q<42;q++)
            if((pairMask[p]&~pairMask[q])==0)images[p]|=1<<(q-24);
        // Record exactly the 24 relabelings taking each p to the identity.
        for(int p=0;p<24;p++){
            List<int[]> tr=new();
            foreach(var X in P)foreach(var Y in P){
                if(!vals.All(x=>X[x]==Y[P[p][x]]))continue;
                int[] perm=new int[42];
                for(int j=0;j<42;j++){
                    int v=0;
                    foreach(int a in vals)foreach(int b in vals)if((pairMask[j]>>(a+4*b)&1)>0)v|=1<<(X[a]+4*Y[b]);
                    perm[j]=Array.IndexOf(pairMask,v);
                }
                if(perm.Distinct().Count()!=42||perm[p]!=0||perm.Min()!=0)throw new Exception("action");
                tr.Add(perm);
            }
            if(tr.Count!=24)throw new Exception("orbit");
            perms[p]=tr.ToArray();
        }
        // First construct the three product types. For H enumerate words, don't lift a subspace.
        for(int p=0;p<24;p++)for(int q=0;q<24;q++)foreach(int i in vals)foreach(int j in vals){
            int x=P[p][i],y=P[q][j],k=id(p,q);
            grid[k]|=Set.E(addr(i,x,j,y));grid[L+k]|=Set.E(addr(i,j,x,y));grid[M+k]|=Set.E(addr(i,j,y,x));
        }
        for(int p=24;p<42;p++)for(int q=24;q<42;q++)
        foreach(int a in vals)foreach(int b in vals)if(split(p,a,b)==0)
        foreach(int c in vals)foreach(int d in vals)if(split(q,c,d)==0){
            int aa=1+(p-24)/6,bb=1+(p-24)/2%3,cc=1+(q-24)/6,dd=1+(q-24)/2%3;
            int half=block(a,aa);
            int bit=inner(a,aa)^inner(b,bb)^inner(c,cc)^inner(d,dd);
            for(int x=0;x<4;x++)if(((x>>half)&1)==bit)
                grid[id(p,q)+4*(half^block(c,cc))+x]|=Set.E(addr(a,b,c,d));
        }
        if(grid.Distinct().Count()!=4320||grid.Any(z=>z.size!=16))throw new Exception("planes");
        // Check all pairs of points in each generated tile, and the single-cell loss bound.
        foreach(var tile in grid){
            for(int i=0;i<256;i++)if(!(tile&Set.E(i)).empty)for(int j=0;j<i;j++)if(!(tile&Set.E(j)).empty){
                int z=i^j;
                if((BitOperations.PopCount((uint)((z|z>>1)&85))&1)!=0)throw new Exception("non-singular");
            }
            foreach(var test in wrong)if((tile&test).size is >0 and <4)throw new Exception("one-cell");
        }
    }
    static ulong relabel(int[] a,int m,int[] p){
        // Sort by counting the positions inserted into a packed base-64 word, low digit first.
        ulong key=0;
        for(int j=0;j<m;j++){
            ulong v=(ulong)(uint)p[a[j]];int t=0;
            while(t<6*j&&((key>>t)&63UL)<v)t+=6;
            ulong lo=key&((1UL<<t)-1);
            key=lo|(v<<t)|((key-lo)<<6);
        }
        return key;
    }
    static bool canonical(int[] a,int m){
        for(int j=0;j<m&&a[j]<24;j++)if(j==0||a[j-1]!=a[j]){
            foreach(var p in perms[a[j]]){
                ulong v=relabel(a,m,p);
                for(int u=0;u<m;u++,v>>=6){
                    int x=(int)(v&63UL);
                    if(x<a[u])return false;
                    if(x>a[u])break;
                }
            }
        }
        return true;
    }
    sealed class Profile {
        public int[] list,delta;public int gap,min;
        public Profile(int[] a,int g,int[] c){
            list=(int[])a.Clone();gap=g;
            delta=c.Select(x=>Math.Max(0,x-a.Length)).ToArray();
            min=delta.Sum();
        }
    }
    static List<Profile> catalog(int k,int t){
        int n=k+t,other=Math.Max(0,18-3*k-t);
        List<Profile> store=new();
        int[] arr=new int[n],cnt=new int[16];
        void fill(int pos,int seen){
            int lack=Math.Max(other,18-BitOperations.PopCount((uint)seen)-(n-pos)-2*Math.Max(0,k-pos));
            int max=15-2*(lack+other);
            if(max<0||max<8&&((n&1)!=0||t==1||t==0&&n%4!=0))return;
            if(max<8)max=0;
            int sum=0;
            for(int b=0;b<16;b++)sum+=Math.Max(0,cnt[b]-n);
            if(sum>max)return;
            // A non-canonical prefix remains non-canonical after appending larger symbols.
            if(pos>1&&!canonical(arr,pos))return;
            if(pos==n){store.Add(new Profile(arr,lack,cnt));return;}
            int start=pos==0?0:pos==k?24:arr[pos-1];
            int stop=pos==0?1:pos<k?24:42;
            for(int s=start;s<stop;s++){
                arr[pos]=s;
                int inc=pos<k?4:2;
                for(uint v=(uint)pairMask[s];v!=0;v&=v-1)cnt[BitOperations.TrailingZeroCount(v)]+=inc;
                fill(pos+1,seen|images[s]);
                for(uint v=(uint)pairMask[s];v!=0;v&=v-1)cnt[BitOperations.TrailingZeroCount(v)]-=inc;
            }
        }
        fill(0,0);
        return store.OrderBy(p=>p.gap).ThenBy(p=>p.min).ToList();
    }
    // A leaf needs at least one copy of every missing test unless it pays for all copies.
    // Each selected test is assigned to one group. Losses on both copies of a core point
    // are charged once by recomputing the UNION, never the sum. Only some tests used here.
    int[] pick=new int[16],active=new int[96];
    Set[] rest=new Set[16];
    int[,] chosenCells=new int[16,6];
    int limit;
    bool possible(int idx,int fees){
        Set seen=default,twice=default;
        for(int i=0;i<16;i++){twice|=seen&rest[i];seen|=rest[i];}
        int avail=limit+seen.size-256-fees;
        if(avail<0)return false;
        if(idx==0)return true;
        int min=18,best=0;
        for(int j=0;j<idx;j++){
            int c=active[j],edge=c/16;
            int count=avail>=(edge==0||edge==5?5:2)?1:0;
            for(int i=0;i<16&&count<min;i++)
                if(chosenCells[i,edge]<2&&((rest[i]&wrong[c])-twice).size<=avail)count++;
            if(count==0)return false;
            if(count<min){best=j;min=count;}
        }
        int u=active[best],e=u/16;
        active[best]=active[idx-1];active[idx-1]=u;
        int cost=e==0||e==5?5:2;
        if(avail>=cost&&possible(idx-1,fees+cost))return true;
        for(int i=0;i<16;i++)if(chosenCells[i,e]<2){
            Set old=rest[i];
            if(((old&wrong[u])-twice).size>avail)continue;
            rest[i]=old-wrong[u];
            bool bounded=e!=0&&e!=5&&(pick[i]<L||pick[i]>=H);
            if(bounded)chosenCells[i,e]++;
            bool valid=possible(idx-1,fees);
            if(bounded)chosenCells[i,e]--;
            rest[i]=old;
            if(valid)return true;
        }
        return false;
    }
    long[] stats=new long[22];
    void examine(int d){
        stats[4+d]++;
        int cnt=0;
        for(int i=0;i<16;i++)rest[i]=grid[pick[i]];
        for(int j=0;j<96;j++){
            int pos=0;
            while(pos<16&&!(rest[pos]&wrong[j]).empty)pos++;
            if(pos==16)active[cnt++]=j;
        }
        if(possible(cnt,0)){stats[20]++;throw new Exception("survivor "+string.Join(" ",pick));}
    }
    // For a valid collection there are no triples, so the intersections with all
    // earlier planes simply add. Build bins indexed by the incremental overlap.
    static byte[][] cost;
    static void costs(){
        cost=new byte[4320][];
        for(int i=0;i<4320;i++){
            cost[i]=new byte[H];
            for(int j=L;j<H;j++)cost[i][j]=(byte)(grid[i]&grid[j]).size;
        }
    }
    const int span=1152;
    // At each step select a cheapest remaining member of the proposed target set,
    // breaking ties by ID. Other slots cannot have smaller *current* cost.
    int[][] candidates=Enumerable.Range(0,17).Select(i=>new int[span]).ToArray();
    int[] len=new int[17],bin=new int[17];
    int lowest(int pos,int required,int room){
        if(len[pos]<required)return -1;
        int sum=0;
        for(int i=0;i<=room;i++){
            int take=Math.Min(required,bin[i]);
            sum+=i*take;
            if(sum>room)return -1;
            if((required-=take)==0)return sum;
        }
        return -1;
    }
    int fresh(Set seen,Set twice,int room){
        int[] q=candidates[k];
        int z=0;Array.Clear(bin);
        for(int j=H-1;j>=L;j--){
            int c=(seen&grid[j]).size;
            if(c>room||!(twice&grid[j]).empty)continue;
            bin[c]++;q[z++]=(c<<12)|j;
        }
        len[k]=z;
        return lowest(k,16-n,room);
    }
    int filter(int pos,int pivot,int added,Set twice,int req,int room){
        int[] src=candidates[pos],dest=candidates[pos+1];var row=cost[added];
        int z=0;Array.Clear(bin);
        for(int u=0;u<len[pos];u++){
            int x=src[u];if(x<=pivot)continue;
            int j=x&4095;
            int cur=(x>>12)+row[j];
            if(cur>room||!(twice&grid[j]).empty)continue;
            bin[cur]++;dest[z++]=(cur<<12)|j;
        }
        len[pos+1]=z;
        return lowest(pos+1,req,room);
    }
    void more(int pos,Set seen,Set twice,int room){
        int req=16-pos,max=room/req;
        var V=candidates[pos];
        for(int s=0;s<len[pos];s++){
            int token=V[s],price=token>>12;if(price>max)continue;
            int j=token&4095;pick[pos]=j;
            Set U=grid[j],rep=twice|(seen&U);
            if(req==1){examine(rep.size);continue;}
            if(filter(pos,token,j,rep,req-1,room-price)>=0)
                more(pos+1,seen|U,rep,room-price);
        }
    }
    // In each projected cell final double-count minus holes equals delta.
    // Once all surplus there has been used, further doubles consume extra room.
    Profile X,Y;
    int n,k,ceil;
    int[] counts=new int[32];
    bool projection(Set rep){
        int a=ceil-X.min,b=ceil-Y.min;
        if(rep.size<=Math.Min(a,b))return true;
        Array.Clear(counts);
        for(int j=0;j<4;j++)for(var v=rep.Word(j);v!=0;v&=v-1){
            int z=64*j+BitOperations.TrailingZeroCount(v);
            if(++counts[z&15]>X.delta[z&15]&&--a<0)return false;
            if(++counts[(z>>4)+16]>Y.delta[z>>4]&&--b<0)return false;
        }
        return true;
    }
    void cross(int pos,int left,Set seen,Set twice,int room,int floor){
        if(pos==k){
            stats[1]++;
            floor=fresh(seen,twice,room);
            if(floor<0)return;
            stats[2]++;
        }
        if(pos==n){stats[3]++;more(pos,seen,twice,room);return;}
        int x=X.list[pos];
        int below=pos>0&&x==X.list[pos-1]?pick[pos-1]:-1;
        int prev=-1;
        // Count multiplicities by using the rightmost remaining copy of each symbol.
        for(int h=pos<k?k-1:n-1;h>=(pos<k?0:k);h--)if((left&(1<<h))!=0){
            int y=Y.list[h];if(prev==y)continue;prev=y;
            int from=id(x,y);int upto=from+(pos<k?1:8);
            for(int j=upto-1;j>=from&&j>below;j--){
                var u=grid[j];
                if(!(u&twice).empty)continue;
                var inter=u&seen;
                int next=room-inter.size;
                if(next<floor)continue;
                var rep=twice|inter;
                if(!inter.empty&&!projection(rep))continue;
                int z=0;
                if(pos>=k){
                    z=filter(pos,-1,j,rep,16-n,next);
                    if(z<0)continue;
                }
                pick[pos]=j;
                cross(pos+1,left^(1<<h),seen|u,rep,next,z);
            }
        }
    }
    void solve(int kk,Profile a,Profile b){
        X=a;Y=b;n=a.list.Length;k=kk;
        limit=15-2*(a.gap+b.gap);
        if(limit<0)return;
        ceil=limit<8?0:limit;
        if(ceil<a.min||ceil<b.min)return;
        stats[0]++;
        cross(0,(1<<n)-1,default,default,ceil,0);
    }
    public static void Run(string args,int workers,bool dry){
        init();if(!dry)costs();
        foreach(string key in args.Split(' ',StringSplitOptions.RemoveEmptyEntries)){
            int kk=key[0]-'0',t=key[1]-'0';
            var tm=Stopwatch.StartNew();
            var rows=catalog(kk,t);
            long[] nums=new long[22];
            if(!dry)Parallel.For(0,rows.Count,new ParallelOptions{MaxDegreeOfParallelism=workers},i=>{
                Sweep unit=new();
                for(int j=i;j<rows.Count;j++)unit.solve(kk,rows[i],rows[j]);
                lock(nums){for(int u=0;u<22;u++)nums[u]+=unit.stats[u];}
            });
            string slots=string.Join(",",rows.GroupBy(z=>z.gap).Select(g=>$"{g.Key}={g.Count()}"));
            Console.WriteLine($"{key} {rows.Count} {slots} "+string.Join(" ",nums)+$" {tm.Elapsed.TotalSeconds:F2}");
        }
    }
}}
