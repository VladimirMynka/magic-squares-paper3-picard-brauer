#include<bits/stdc++.h>
using namespace std;
const int N=2000000;
int p[N],e[N][18],n=1;
bool change;
vector<string> R;
int root(int x){return p[x]==x?x:p[x]=root(p[x]);}
void join(int x,int y){
  x=root(x); y=root(y);
  if(x==y)return;
  if(x>y)swap(x,y);
  p[y]=x; change=true;
  for(int a=0;a<17;a++)if(e[y][a]){
    if(e[x][a])join(e[x][a],e[y][a]);
    else e[x][a]=e[y][a];
  }
}
void edge(int x,int a,int y){
  x=root(x); y=root(y);
  if(e[x][a])join(e[x][a],y); else e[x][a]=y;
  x=root(x); y=root(y);
  if(e[y][a])join(e[y][a],x); else e[y][a]=x;
  change=true;
}
void scan(int x,string const&w){
  int i=0,j=w.size(),y=x;
  while(i<j&&e[x][w[i]-48])x=root(e[x][w[i++]-48]);
  while(i<j&&e[y][w[j-1]-48])y=root(e[y][w[--j]-48]);
  if(i==j)join(x,y);
  else if(i+1==j)edge(x,w[i]-48,y);
}
int main(){
  p[1]=1;
  string a="012345678",z[9];
  R.push_back(a);
  for(int i=0;i<9;i++)z[i]=a[i];
  int k=9;
  for(string b;cin>>b;){
    auto i=a.find_first_of(b);
    assert(i!=string::npos && a.find_last_of(b)-i+1==b.size());
    b=a.substr(i,b.size());
    reverse(a.begin()+i,a.begin()+i+b.size());
    string c;
    if(b.size()==3){assert(k<17); c=char(48+k++);}
    for(char u:b)for(char v:b)if(u<v){
      auto t=z[u-48]+z[v-48];
      R.push_back(t+t+c);
    }
    if(c.size()){
      for(char u:b){auto t=z[u-48]+c; R.push_back(t+t);}
      z[b[1]-48]+=c;
    }
  }
  assert(k==17 && R.size()==61);
  int j=1;
  while(true){
    do{
      change=false;
      for(int i=1;i<=n;i++)if(root(i)==i)for(auto&w:R)scan(i,w);
    }while(change);
    int end=n;
    for(;j<=end;j++)if(root(j)==j)for(int a=0;a<k;a++)if(!e[j][a]){
      if(++n>=N)return 2;
      p[n]=n; edge(j,a,n);
    }
    int count=0;
    for(int i=1;i<=n;i++)count+=root(i)==i;
    cerr<<n<<" "<<count<<endl;
    if(n==end)break;
  }
  // Optional closed table. Row labels are surviving allocation numbers.
  if(const char* path=getenv("COSET_TABLE")){
    ofstream out(path);
    out.exceptions(ios::failbit|ios::badbit);
    out<<k<<" "<<R.size()<<"\n";
    for(auto&w:R){
      out<<w.size();
      for(char c:w)out<<" "<<c-48;
      out<<"\n";
    }
    for(int i=1;i<=n;i++)if(root(i)==i){
      out<<i;
      for(int a=0;a<k;a++){
        int y=root(e[i][a]);
        assert(y && root(e[y][a])==i);
        out<<" "<<y;
      }
      out<<"\n";
      for(auto&w:R){
        int y=i;
        for(char c:w)y=root(e[y][c-48]);
        assert(y==i);
      }
    }
    out.close();
  }
}
