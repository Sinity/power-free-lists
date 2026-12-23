// exact F_k(h), k<=J, for words h given on stdin; sequence c from k/d (plus)
#include <cstdio>
#include <cstdlib>
#include <string>
#include <iostream>
using namespace std; typedef long long ll; typedef unsigned long long U;
int J,c[200],base; ll cnt[80];
bool bad(U w,int n){ for(int p=1;p+c[p]<=n;p++) if(!((w^(w>>p))&((1ULL<<c[p])-1))) return true; return false; }
void dfs(U w,int n){ cnt[n-base]++; if(n-base==J) return; for(U x=0;x<2;x++){U v=w<<1|x; if(!bad(v,n+1)) dfs(v,n+1);} }
int main(int ac,char**v){ int k=atoi(v[1]),d=atoi(v[2]); J=atoi(v[3]); for(int p=1;p<200;p++)c[p]=2*p+k*p/d+1; string s;
 while(cin>>s){ for(ll&x:cnt)x=0; U w=0;int n=0; bool ok=true; for(char ch:s){w=w<<1|(U)(ch-'0');n++; if(bad(w,n))ok=false;} base=n; if(ok)dfs(w,n); cout<<s; for(int i=0;i<=J;i++)cout<<' '<<cnt[i]; cout<<endl; } }
