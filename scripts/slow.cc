// Second, deliberately simple program: V (adaptive minimum) and T (constant list), straight from the definitions.
// Every new word is tested as a whole: all factors, all periods. No code shared with beyond.cc.
// usage: slow CLASS q n [cap]   cap = most letters in all (then V is an upper bound of the true minimum)
// CLASS: "5/3" or "5/3+" (exponent), "5/3p2" (periods >= 2), "ab2" "ab3" (abelian powers), "ABBA" (pattern),
//        "c1,2,4,5" (period p forbidden from c(p) equal pairs on; after the list c grows by 1)
#include <algorithm>
#include <cstdio>
#include <string>
#include <vector>
using std::string; using std::vector; typedef long long ll;
string cl; int q,n,cap; ll num,den,plus_,minp=1; vector<int> cs;
bool power(const string&x){ for(size_t p=minp;p<x.size();p++){ if(x.compare(p,string::npos,x,0,x.size()-p))continue;
  ll m=x.size(),P=p; if(cl[0]=='c'){ ll c=p<=cs.size()?cs[p-1]:cs.back()+(ll)(p-cs.size()); if(m-P>=c)return true; }
  else if(plus_?m*den>num*P:m*den>=num*P)return true;} return false; }
bool abel(const string&x,int k){ size_t m=x.size(); if(m%k)return false; string a=x.substr(0,m/k); std::sort(a.begin(),a.end());
  for(int i=1;i<k;i++){string b=x.substr(i*m/k,m/k);std::sort(b.begin(),b.end());if(a!=b)return false;} return true; }
bool pat(const string&x,size_t at,size_t i,vector<string>&im){ if(i==cl.size())return at==x.size(); string&v=im[cl[i]-'A'];
  if(!v.empty())return x.compare(at,v.size(),v)==0&&pat(x,at+v.size(),i+1,im);
  for(size_t m=1;at+m<=x.size();m++){ im[cl[i]-'A']=x.substr(at,m); if(pat(x,at+m,i+1,im)){im[cl[i]-'A']="";return true;} } im[cl[i]-'A']=""; return false; }
bool bad(const string&w){ for(size_t i=0;i<w.size();i++)for(size_t m=1;i+m<=w.size();m++){ string x=w.substr(i,m);
  if(cl[0]=='a'){ if(abel(x,cl[2]-'0'))return true; } else if(cl[0]>='A'&&cl[0]<='Z'){ vector<string> im(26); if(pat(x,0,0,im))return true; }
  else if(power(x))return true; } return false; }
ll T(const string&w){ if((int)w.size()==n)return 1; ll s=0; int k=0; for(char c:w)k=std::max(k,c-'a'+1);
  for(int x=0;x<std::min(k+1,q);x++){ string v=w+char('a'+x); if(!bad(v))s+=(x==k?q-k:1)*T(v);} return s; }
ll V(const string&w){ if((int)w.size()==n)return 1; int k=0; for(char c:w)k=std::max(k,c-'a'+1); vector<ll> a;
  for(int x=0;x<k;x++){ string v=w+char('a'+x); a.push_back(bad(v)?0:V(v)); }
  if(k<cap){ ll f=V(w+char('a'+k)); for(int i=0;i<std::min(q,cap-k);i++)a.push_back(f); }
  std::sort(a.begin(),a.end()); ll s=0; for(int i=0;i<q;i++)s+=a[i]; return s; }
int main(int ac,char**av){ cl=av[1];q=atoi(av[2]);n=atoi(av[3]);cap=ac>4?atoi(av[4]):26;
  if(cl[0]=='c'){ for(size_t i=1;i<cl.size();){cs.push_back(atoi(cl.c_str()+i));i=cl.find(',',i);if(i==string::npos)break;i++;} }
  else if(cl[0]!='a'&&(cl[0]<'A'||cl[0]>'Z')){ sscanf(cl.c_str(),"%lld/%lld",&num,&den);plus_=cl.back()=='+';auto p=cl.find('p');if(p!=string::npos)minp=atoi(cl.c_str()+p+1); }
  ll t=T(""),v=V(""); printf("%-14s q=%d n=%d cap=%d  V=%lld T=%lld %s\n",cl.c_str(),q,n,cap,v,t,v<t?"V<T":v==t?"equal":"V>T"); }
