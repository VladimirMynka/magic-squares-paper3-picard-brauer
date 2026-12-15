const assert=require("node:assert/strict")
const range=n=>Array.from({length:n},(_,i)=>i),cells=range(9),bits=r=>cells.filter(i=>r>>i&1)
const grid=cells.map(i=>[1,Math.floor(i/3)-1,i%3-1])
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0)
const cross=([a,b,c],[d,e,f])=>[b*f-c*e,c*d-a*f,a*e-b*d]
const perms=range(8).map(k=>cells.map(i=>{let [a,b]=grid[i].slice(1);if(k&1)[a,b]=[b,a];return 4+(k&2?-3:3)*a+(k&4?-1:1)*b}))
const move=(r,p)=>bits(r).reduce((s,i)=>s|(1<<p[i]),0)
const masks=["","E","A","B","AB","AC","AE","AF","AJ","BD","BE","BH"].map(s=>511-[...s].reduce((r,l)=>r+(1<<[7,0,5,2,4,6,3,8,1]["ABCDEFGHJ".indexOf(l)]),0))
const reps=[500,380,469,504,492,476,444,252,442,485,365,490,378,462,350,238,495]
const S=[0,1,0],D=[0,0,1],M=[1,0,0],A=[3,1,1],B=[2,1,0]
const lines=[[A],[],[S],[S,B],[],[S],[],[S],[[0,1,1]],[A],[D,M],[S,B],[S,B],[S],[D,S,[1,-1,-1]],[D,S,M,1],[M,2,3]]
const ks=[[-2],[],[1],[1,-1],[],[1],[],[1],[1],[-2],[1,-1],[1,-3],[1,3],[1],[1,1,2],[1,1,-1,3],[1,-1,3]]
const rad=[1,-1,2,-2,3,-3,6,-6],cl=a=>{let i=rad.findIndex(x=>a*x>0&&Number.isInteger(Math.sqrt(a*x)));assert(i>=0);return i}
const trip=[[1,1,0],[1,0,1],[0,1,-1],[0,0,1],[0,1,1],[1,0,-1],[0,1,0],[1,-1,0]].map(P=>[cells.reduce((s,i)=>s+(!dot(P,grid[i])<<i),0),P])
function data(T){
  let cs=[],ns=[]
  for(let r=1;r<=511;r++)if((r&T)==r){
    let b=bits(r)
    if(b.length==4&&!trip.some(([t])=>(t&r)==t)){
      let L=cross(cross(grid[b[0]],grid[b[1]]),cross(grid[b[2]],grid[b[3]]))
      let a=b.reduce((s,i)=>s*(L[2]?L[2]-grid[i][2]*L[0]||L[2]*grid[i][1]-grid[i][2]*L[1]:L[1]?L[1]-grid[i][1]*L[0]||L[1]*grid[i][2]:grid[i][1]||grid[i][2]),1)
      cs.push({r,L,k:cl(a)})
    }
    let j=reps.findIndex(q=>perms.some(p=>move(q,p)==r))
    if(j>=0){
      let h=perms.findIndex(p=>move(reps[j],p)==r)
      for(let [z,l] of lines[j].entries()){
        let L=l
        if(Array.isArray(l)){let [a,b,c]=l;L=[a,h&2?-1:1,h&4?-1:1];L[1]*=h&1?c:b;L[2]*=h&1?b:c}
        cs.push({r,L,k:cl(ks[j][z]),h})
      }
    }
  }
  for(let [t,P] of trip)if((t&T)==t){
    let a=bits(T-t).map(i=>cl(dot(grid[i],P))), g=a.slice(1).map(x=>x^a[0])
    let chars=range(1<<g.length).map(x=>bits(x).reduce((s,i)=>s^g[i],0))
    ns.push({t,g,chars})
  }
  return {cs,ns}
}
const hist=l=>range(8).map(i=>l.filter(x=>x==i).length)


// The following formulas encode the real wiring. Arithmetic constraints
// on the ordering are listed separately in the accompanying text.
function frac(u,v){assert(v!=0);return v<0?[-u,-v]:[u,v]}
const compare=([a,b],[c,d])=>a*d-b*c
const initial=([a,b,c])=>frac((4*b+c)*101*67,4*(6767*a+67*b+101*c))
const xy=([m,s,d])=>[frac(268*(101*s-m),27068*d-404*m-67*(101*s-m)),m]
const param=(l,h,m,s,d)=>l==1?3*m*m-4*(s*s+d*d)+(h?-4:4)*s*d:m*m-s*s-(l==2?1:-3)*d*d
function arrange(T){
  let a=bits(T), ev=[]
  for(let i of a)for(let j of a)if(i<j){
    let P=cross(grid[i],grid[j]), b=a.filter(k=>dot(grid[k],P)==0)
    if(i==b[0]&&j==b[1]){
      let [x,y]=xy(P)
      ev.push({x,y,P,b,t:b.reduce((s,k)=>s+(1<<k),0)})
    }}
  ev.sort((u,v)=>compare(u.x,v.x))
  let N=1
  for(let e of ev){e.off=N;N+=e.b.length+(e.b.length==3)}
  return {a,ev,N}
}
const save=process.env.MATRIX_DIR
function write(name,obj){
  if(save)require("node:fs").writeFileSync(save+"/"+name+".json.gz",
    require("node:zlib").gzipSync(JSON.stringify(obj)+"\n"))
}
function col(arr,r,L,h,unit=-1) {
  let {a,ev,N}=arr, out=range(N).map(()=>0), b=bits(r)
  let seq=b.map(i=>({i,s:-1,v:+(i==unit),m:initial(grid[i])}))
  let aux=[],coinc=-1,gap=[]
  if(Array.isArray(L)){
    coinc=a.find(i=>cross(L,grid[i]).every(x=>x==0))??-1
    aux.push({i:9,s:1,v:1,m:initial(L)})
    if(coinc>=0)assert(!b.includes(coinc))
  }else if(L){
    // Isolating intervals and relative signs in the text.
    let [u,v]=L==1?(h?[-13534,12938]:[-10476,10344]):L==2?[-10447,10174]:[-8998,9024]
    aux.push({i:9,s:1,v:1,m:[u,10000]},{i:10,s:1,v:L==3?1:-1,m:[v,10000]})
    if(L==3)gap.push({x:[-12081,10000],side:-1},{x:[30541,10000],side:1})
  }
  seq.push(...aux);seq.sort((a,b)=>compare(a.m,b.m))
  const prod=l=>l.reduceRight((s,o)=>o.v+o.s*s,0)
  out[0]=prod(seq)
  function swap(j,pos=true){
    let x=seq[j],y=seq[j+1]
    if(pos)y.v=x.s*y.v+(1-y.s)*x.v
    else x.v=y.s*(x.v+(x.s-1)*y.v)
    seq[j]=y;seq[j+1]=x
  }
  function reverse(j,n){for(let i=1;i<n;i++)for(let k=j+i-1;k>=j;k--)swap(k)}
  let events=ev.map(e=>({...e,B:e.b.filter(i=>b.includes(i))}))
  if(L==1)for(let i of b){
    let [_,s,d]=grid[i],v=h?-s:s,p=6+6*v+3*d,q=-6*(1+v+d)
    let a=p?-q:1,c=2*p
    let contact=[6*a*a-6*a*c+2*c*c,(h?-1:1)*(6*a*a-6*a*c+c*c),3*a*a-6*a*c+2*c*c]
    assert(!dot(contact,grid[i])&&!param(L,h,...contact))
    let [x,y]=xy(contact)
    events.push({x,y,B:[i],tangent:i,P:contact})
  }
  for(let e of events.concat(gap).sort((a,b)=>compare(a.x,b.x))){
    let {x,y,P,B,off}=e
    if(e.side){
      if(e.side<0){
        let j=seq.findIndex(o=>o.i==9);assert(j==4&&seq[j+1].i==10&&seq[j].v==seq[j+1].v)
        while(j>0){swap(j-1);swap(j,false);j--}
      }else{
        let j=0
        while(j<4){swap(j+1);swap(j,false);j++}
        assert(seq[j].v==seq[j+1].v)
      }
      continue
    }
    let ids=B.slice(), tang=-1
    if(L&&B.length){
      if(Array.isArray(L)){if(!dot(P,L))ids.push(9)}
      else if(e.tangent!=null||!param(L,h,...P)){
        // Sign of the fibre derivative at the collision
        let [m,s,d]=P
        let der=L==1?3*m*6767-4*(67*s+101*d)+(h?-2:2)*(67*d+101*s):
         m*6767-67*s-(L==2?1:-3)*101*d
        let den=27068*d-404*m-67*(101*s-m)
        assert(der*den!=0)
        ids.push(der*den<0?9:10)
        if(L==1)tang=e.tangent
        else tang=B.find(i=>{let [m,s,d]=P
          return cross([m,-s,(L==2?-1:3)*d],grid[i]).every(x=>x==0)})??-1
      }
    }
    if(ids.length==0)continue
    let j=seq.findIndex(o=>ids.includes(o.i)),n=ids.length
    let part=seq.slice(j,j+n)
    assert(part.every(o=>ids.includes(o.i)))
    let old=part.map(o=>o.v)
    function half(){
      reverse(j,n)
      if(tang>=0){
        let k=seq.findIndex(o=>o.i==tang),w=seq.findIndex(o=>o.i>=9&&ids.includes(o.i))
        assert(Math.abs(k-w)==1);swap(Math.min(k,w))
      }}
    if(e.b?.length==3&&B.length%2==0)out[off+3]=2*prod(part)
    half();let next=seq.slice(), tmp=part.map(o=>o.v);half()
    for(let [k,o] of part.entries()){
      if(o.i>=9||B.length<2)assert.equal(o.v,old[k])
      else out[off+e.b.indexOf(o.i)]=o.v-old[k]
      o.v=tmp[k]
    }
    seq=next
  }
  assert.equal(out[0],prod(seq))
  if(aux.length==2)[aux[0].m,aux[1].m]=[aux[1].m,aux[0].m]
  assert(seq.every((o,j)=>!j||compare(seq[j-1].m,o.m)>0))
  return out
}


const mod=65536,lo=x=>x&-x
function insert(B,x){
  let n=x.length
  for(let j=0;j<n;j++){
    if(!x[j])continue
    if(!B[j]||lo(x[j])<B[j][j]){
      let a=x[j]/lo(x[j]),v=1
      for(let k=0;k<4;k++)v=Math.imul(v,2-Math.imul(a,v))&65535
      for(let k=j;k<n;k++)x[k]*=v
      let y=B[j];B[j]=x;x=y
      if(!x)return
    }
    let y=B[j],c=x[j]/y[j]
    for(let k=j;k<n;k++)x[k]-=c*y[k]
  }
}
function snf(rows,n){
  let a=rows.map(x=>x.slice()),s=[]
  for(let j=0;j<n;j++){
    let p,q,w=mod
    outer:for(let i=j;i<a.length;i++)for(let k=j;k<n;k++){
      let u=lo(a[i][k])
      if(u&&u<w){p=i;q=k;w=u;if(u==1)break outer}
    }
    assert(w<mod)
    s.push(Math.log2(w));[a[p],a[j]]=[a[j],a[p]]
    for(let i=j;i<a.length;i++){let b=a[i];[b[j],b[q]]=[b[q],b[j]]}
    let b=a[j],r=b[j]/w,v=1
    for(let k=0;k<4;k++)v=Math.imul(v,2-Math.imul(r,v))&65535
    for(let i=j+1;i<a.length;i++){
      let d=a[i],c=(d[j]/w*v)&65535
      if(c)for(let k=j;k<n;k++)d[k]-=c*b[k]
    }
  }
  return s
}
const parity=x=>{x^=x>>>8;x^=x>>>4;return 0x6996>>>(x&15)&1}
const sg=(r,s)=>1-2*parity(r&s)
function lattice(T){
  let arr=arrange(T),{a,ev,N}=arr,{cs,ns}=data(T)
  let sheets=range(512).filter(s=>(s&T)==s&&s<1<<a.at(-1)),m=sheets.length
  let v=[],idx=range(9).map(()=>[])
  for(let i of a)for(let s of sheets){
    let t=s^(1<<i);if(t>sheets.at(-1))t^=T
    if(s<t){if(t-(t&-t)==s&&i!=a.at(-1))continue
      idx[i][s]=v.length+1;idx[i][t]=-idx[i][s];v.push([i,s])}
  }
  let r0=v.length,n0=1+cs.length,n=r0+n0
  assert.equal(r0,a.length*m/2-m+1)
  let G=[1,2,4].map(g=>[1,...cs.map(({k},j)=>sg(k,g)*(j+2))])
  let ex={}
  for(let {t,g,chars} of ns){
    let e=ev.find(e=>e.t==t)
    let b=bits(T-t)
    ex[e.off+3]=s=>n0+ns.slice(0,ns.findIndex(o=>o.t==t)).length*chars.length+b.slice(1).reduce((u,i,j)=>u+(((s>>i^s>>b[0])&1)<<j),0)
    for(let [z,h] of G.entries()){
      let d=g.reduce((u,k,i)=>u+((k>>z&1)<<i),0)
      h.push(...range(chars.length).map(x=>n-r0+1+(x^d)))
    }
    n+=chars.length
  }
  let w=range(N).map(()=>range(9).map(()=>new Int32Array(512)))
  for(let r=1;r<=511;r++)if((r&T)==r&&!parity(r))for(let i of bits(r)){
    let c=col(arr,r,null,0,i)
    for(let j=0;j<N;j++)if(c[j])for(let s of sheets){
        let z=w[j][i][s]+sg(r,s)*c[j]
        assert.equal(z,z|0)
        w[j][i][s]=z
      }
  }
  let C=cs.map(o=>col(arr,o.r,o.L,o.h)),B=[]
  const raw=[]
  for(let j=0;j<N;j++){
    let l=[]
    for(let i of a)for(let u of sheets)if(w[j][i][u]&&((i==a.at(-1)?u<(T^u^(1<<i)):!(u>>i&1)))){
      let f=w[j][i][u]/(m/2);assert(Number.isInteger(f));l.push([i,u,f])
    }
    for(let s of sheets){
      let row=new Uint16Array(n)
      for(let [i,u,f] of l){let z=idx[i][u^s];if(z>0)row[z-1]+=f;else if(z<0)row[-z-1]-=f}
      if(ex[j])row[r0+ex[j](s)]=1
      if(!j)row[r0]=1
      for(let k=0;k<cs.length;k++)row[r0+1+k]=sg(cs[k].r,s)*C[k][j]
      if(save){
        const sparse=[]
        for(let i=0;i<n;i++)if(row[i])sparse.push(i,row[i])
        raw.push(sparse)
      }
      insert(B,row)
    }
  }
  for(let i=0;i<r0;i++)assert.equal(B[i][i],1)
  let H=B.slice(r0).map(x=>x.slice(r0))
  let sn=snf(H,n-r0)
  write(T+"-rows",{arr,sheets,edges:v,cs,ns,C,n,raw})
  return {G,H,sn,n:n-r0}
}
function calc(T){
  let F=lattice(T), {G,H,sn,n}=F, D=[]
  audit(T,F)
  const dense=b=>b.map(x=>Array.from(x))
  const cert={G,H:dense(H),sn,levels:[]}
  for(let g of G)for(let v of H){
    let x=v.map((z,i)=>Math.sign(g[i])*v[Math.abs(g[i])-1]-z)
    insert(D,x)
  }
  let rho=hist([0,...data(T).cs.map(o=>o.k),...data(T).ns.flatMap(o=>o.chars)])[0],u=sn.reduce((s,x)=>s+x,0),d=[]
  for(let j=1;j<=4;j++){
    let b=D.map(x=>x.slice())
    for(let v of H)insert(b,v.map(z=>z<<j))
    let val=snf(b,n)
    cert.levels.push({j,basis:dense(b),val})
    d.push(val.reduce((s,x)=>s+x,0)-u-rho*j)
  }
  write(T+"-smith",{...cert,rho,u,d})
  assert.equal(d[0],d[3])
  console.log(T,'index',u,'snf',range(1+Math.max(...sn)).map(i=>sn.filter(x=>x==i).length).join(),'coh',d.join())
}


function isolate(){
  for(let [l,h,r,u,v] of [[1,0,238,-10476,10344],[1,2,427,-13534,12938],
   [2,0,495,-10447,10174],[3,0,495,-8998,9024]]){
    for(let [j,z] of [u,v].entries()){
      for(let k of [-1,1]){
        let y=z+k,m=y*6767,s=-67670000+67*y,d=-16917500+101*y
        let val=((a,b,c)=>l==1?3n*a*a-4n*(b*b+c*c)+(h?-4n:4n)*b*c:a*a-b*b-(l==2?1n:-3n)*c*c)(BigInt(m),BigInt(s),BigInt(d))
        assert(k*(2*j-1)*Math.sign(Number(val))>0)
        let before=bits(r).filter(i=>compare(initial(grid[i]),[y,10000])<0).length
        assert.equal(before,l==1?6*j:l==2?1+6*j:2+4*j)
        if(l==1){
          if(h)s=-s
          let a=3*m-2*s-2*d,b=6*(m-s)
          let sig=[m-s,a,b,a-b,3*a-2*b,3*a-b,2*a-b].reduce((z,x)=>z*Math.sign(x),1)
          assert.equal(sig,h?1:-1)
        }
        if(l==3)assert(BigInt(s)**2n>4n*BigInt(d)**2n)
      }
    }
  }
  for(let [j,z] of [-12081,30541].entries()){
    for(let k of [-1,1]){
      let x=z+k, s=4n*BigInt(x)*6767n,d=(40000n+BigInt(x))*6767n
      let A=6767n**2n-67n**2n+3n*101n**2n,B=-67n*s+303n*d,C=3n*d*d-s*s
      assert((B*B-A*C)*BigInt(k*(2*j-1))>0n)
      let left=bits(495).filter(i=>{let [_,b,c]=grid[i]
        let e=BigInt(b)*s+BigInt(c)*d
        return A*e>B*BigInt(6767+67*b+101*c)})
      assert.deepEqual(left,j?[5,6,7,8]:[0,1,2,5])
      for(let e of arrange(511).ev)assert(Math.abs(compare(e.x,[z,10000]))>e.x[1])
    }
  }
}


function dual(H,sn){
  let a=1<<Math.max(...sn)
  let X=H.map((b,j)=>{
    let x=range(H.length).map(()=>0)
    for(let i=j;i>=0;i--){
      x[i]=((i==j?a:-dot(H[i],x))/H[i][i])%a;assert(Number.isInteger(x[i]))
    }return x})
  return {a,X}
}

function audit(T,F){
  let {H,G,sn,n}=F,{a,X}=dual(H,sn)
  let {cs,ns}=data(T),m=1<<(bits(T).length-1)
  for(let g of G)for(let v of H){
    let w=v.map((z,i)=>Math.sign(g[i])*v[Math.abs(g[i])-1]-z)
    for(let x of X)assert(dot(w,x)%a==0)
  }
  let gram=[m,...cs.map(({r,L})=>-m/2*(bits(r).length==4?2:L==1?16:L>=2?8:r==495?6:4)),...ns.flatMap(o=>o.chars.map(()=>-2))]
  let pairs=[]
  for(let i=0;i<cs.length-1;i++)if(cs[i].r==cs[i+1].r&&cs[i].k==cs[i+1].k)pairs.push(i+1)
  let v=gram.reduce((s,x)=>s+Math.round(Math.log2(Math.abs(x)==3*m?m:Math.abs(x))),0)-2*pairs.length-2*sn.reduce((s,x)=>s+x,0)
  let lx=X.filter(x=>x.some(Boolean))
  for(let x of lx)for(let y of lx){
    let z=x.reduce((s,t,i)=>s+t*y[i]*gram[i],0)
    for(let i of pairs)z+=m*(x[i]*y[i+1]+x[i+1]*y[i])
    assert(z%(a*a)==0)
  }
  console.log(T,'Gram integral, G stable, determinant valuation',v)
}
if(require.main===module){
  isolate()
  for(let T of [...masks,238])calc(T)
}else module.exports={arrange,initial,compare,grid,cells,masks,bits,lattice,data}
