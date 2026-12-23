// Fixed lists: exact minimum of the number of good words over all non-constant sequences L_1..L_n of q-sets, and ties with T_q(n).
// usage: ties q n num den plus maxletters.  Letters are introduced in order, so sequences are taken up to renaming.
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std; typedef long long ll; int q,n,M,cap; ll num,den; int plus_; int c[64];
bool ok(const vector<int>&w){int L=w.size();for(int p=1;p<L;p++){int d=0;while(d+p<L&&w[L-1-d]==w[L-1-d-p])if(++d>=c[p])return false;}return true;}
ll best=1LL<<60,T,seqs=0,ties=0; vector<unsigned> cur,wit;
void go(int i,int used,const vector<vector<int>>&W){
  if(i==n){ bool con=true;for(unsigned x:cur)con&=x==cur[0]; ll s=W.size(); if(con){T=s;return;} seqs++; if(s<best){best=s;wit=cur;ties=0;} if(s==best)ties++; return; }
  for(unsigned m=0;m<(1u<<M);m++){ if(__builtin_popcount(m)!=q)continue; unsigned nw=m>>used; if(nw&(nw+1))continue; // new letters in order
    int u2=used+__builtin_popcount(nw); vector<vector<int>> V; for(auto&w:W)for(int a=0;a<u2;a++)if(m>>a&1){auto v=w;v.push_back(a);if(ok(v))V.push_back(v);}
    cur.push_back(m);go(i+1,u2,V);cur.pop_back(); } }
int main(int a,char**v){q=atoi(v[1]);n=atoi(v[2]);num=atoi(v[3]);den=atoi(v[4]);plus_=atoi(v[5]);M=atoi(v[6]);
  for(int p=1;p<64;p++){ll x=(num-den)*p;c[p]=plus_?x/den+1:(x+den-1)/den;}
  go(0,0,{{}}); printf("q=%d %lld/%lld%s n=%d letters<=%d: T=%lld, least non-constant=%lld (%lld of %lld) %s  at",q,num,den,plus_?"+":"",n,M,T,best,ties,seqs,best>T?"no tie":best==T?"TIE":"BELOW");for(unsigned x:wit)printf(" %x",x);puts("");}
