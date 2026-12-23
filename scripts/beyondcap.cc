// like beyond.cc, but the lists use at most CAP letters in all, so V is an upper bound of the true minimum
// usage: beyondcap CLASS q Nmax CAP
//   CLASS: r5/3 (exponent >= 5/3), r5/3+ (> 5/3), r5/3p2 (periods >= 2 only), a2 (abelian squares), P... (patterns), d... (distances)
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef vector<int> V;
string cls; int q,mode;
int num,den,strict_,minp=1; vector<string> pats; int kind;
bool rep(const int*w,int l){ // suffix of length m, period p, m/p >= num/den (or >)
 for(int p=minp;p<l;p++){int m=p;while(m<l&&w[l-1-(m-p)]==w[l-1-m])m++;
  if(m>p && (strict_? (ll)m*den>(ll)num*p:(ll)m*den>=(ll)num*p))return 1;}return 0;}
bool ab(const int*w,int l,int k){for(int p=1;k*p<=l;p++){array<int,24>c[4];for(int i=0;i<k;i++){c[i].fill(0);for(int j=0;j<p;j++)c[i][w[l-1-i*p-j]]++;}bool e=1;for(int i=1;i<k;i++)e&=c[i]==c[0];if(e)return 1;}return 0;}
bool mt(const int*w,int l,const string&P,int i,map<char,pair<int,int>>&b){ if(i<0)return 1; char c=P[i];auto it=b.find(c);
 if(it!=b.end()){auto [s,n]=it->second;if(n>l)return 0;for(int t=0;t<n;t++)if(w[l-n+t]!=w[s+t])return 0;return mt(w,l-n,P,i-1,b);}
 for(int n=1;n+i<=l;n++){b[c]={l-n,n};if(mt(w,l-n,P,i-1,b)){b.erase(c);return 1;}}b.erase(c);return 0;}
bool bad(const int*w,int l){ if(kind==0)return rep(w,l); if(kind==1)return ab(w,l,num); if(kind==2){for(auto&P:pats){map<char,pair<int,int>>b;if(mt(w,l,P,P.size()-1,b))return 1;}return 0;}
 if(kind==3){for(auto&P:pats){int d=stoi(P);if(l>d&&w[l-1]==w[l-1-d])return 1;}return 0;} return 0;}
void parse(){ auto split=[&](string s){string t;stringstream ss(s);while(getline(ss,t,','))pats.push_back(t);};
 if(cls[0]=='r'){kind=0;strict_=cls.back()=='+';sscanf(cls.c_str()+1,"%d/%d",&num,&den);auto p=cls.find('p');if(p!=string::npos)minp=atoi(cls.c_str()+p+1);}
 else if(cls[0]=='a'){kind=1;num=atoi(cls.c_str()+1);} else if(cls[0]=='P'){kind=2;split(cls.substr(1));} else {kind=3;split(cls.substr(1));}}
int w[40];
bool circ(int n){ int d[80];for(int i=0;i<2*n;i++)d[i]=w[i%n];for(int s=0;s<n;s++)for(int l=1;l<=n;l++)if(bad(d+s,l))return 0;return 1;}
int CAP=99;ll low(int l,int b,int n){ if(l==n)return 1; if(b>=CAP){ll d[40];for(int x=0;x<b;x++){w[l]=x;d[x]=bad(w,l+1)?0:low(l+1,b,n);}sort(d,d+b);ll s=0;for(int i=0;i<q;i++)s+=d[i];return s;} ll c[40];for(int x=0;x<=b;x++){w[l]=x;c[x]=bad(w,l+1)?0:low(l+1,max(b,x+1),n);}
 ll f=c[b];sort(c,c+b);ll s=0;for(int i=0;i<q;i++)s+=(i<b)?min(c[i],f):f;return s;}
ll con(int l,int b,int n){ if(l==n)return mode==2?circ(n):1; ll s=0;for(int x=0;x<=b&&x<q;x++){w[l]=x;if(!bad(w,l+1))s+=con(l+1,max(b,x+1),n)*(x<b?1:q-b);}return s;}
map<V,ll> M; // mode 1
V can(const V&u){map<int,int>m;V r;for(int x:u){auto it=m.emplace(x,(int)m.size()).first;r.push_back(it->second);}return r;}
bool anybad(const V&u){for(int s=0;s<(int)u.size();s++)if(bad(u.data()+s,u.size()-s))return 1;for(int l=1;l<=(int)u.size();l++)if(bad(u.data(),l))return 1;return 0;}
ll two(V u,int n){ if((int)u.size()==n)return 1; V r=can(u);V z(r.rbegin(),r.rend());
 auto it=M.find(r);if(it!=M.end())return it->second; int b=0;for(int x:r)b=max(b,x+1);ll best=LLONG_MAX;
 for(int side=0;side<2;side++){vector<ll>c;for(int x=0;x<=b;x++){V v=r;if(side)v.insert(v.begin(),x);else v.push_back(x);c.push_back(anybad(v)?0:two(v,n));}
  ll f=c[b];c.pop_back();sort(c.begin(),c.end());ll s=0;for(int i=0;i<q;i++)s+=i<b?min(c[i],f):f;best=min(best,s);}
 return M[r]=best;}
int main(int a,char**v){cls=v[1];q=atoi(v[2]);int N=atoi(v[3]);CAP=atoi(v[4]);mode=0;parse();
 string out;int fail=0;ll t=0,x=0;int n;for(n=1;n<=N;n++){t=con(0,0,n);if(mode==1){M.clear();x=two({},n);}else x=low(0,0,n);if(x!=t&&!fail){fail=n;out=" FIRST n="+to_string(n)+" V="+to_string(x)+" T="+to_string(t);if(mode!=2)break;}else if(x!=t)out+=" n="+to_string(n)+":"+to_string(x)+"<"+to_string(t);}
 printf("%-14s q=%d mode=%d %s%s\n",cls.c_str(),q,mode,fail?"FAIL":("ok to "+to_string(N)+" T="+to_string(t)).c_str(),out.c_str());}
