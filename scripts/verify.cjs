// Run from the repository root. No imports from the generating scripts.
const assert=require("node:assert/strict")
const read=name=>JSON.parse(require("node:zlib").gunzipSync(
  require("node:fs").readFileSync("evidence/matrices/"+name+".json.gz")))
function oddInverse(a){
  assert(a&1)
  let v=1
  for(let b=2;b<65536;b*=2)if(a*v&b)v+=b
  return v
}
// Build a triangular generating set using only linear combinations of input
// rows. A separate reverse pass expresses every original row in that set.
function span(rows,n){
  const piv=[]
  for(const input of rows){
    let x=input.slice()
    for(let i=0;i<n;i++)if(x[i]){
      const w=x[i]&-x[i]
      if(!piv[i]||w<piv[i][i]){
        const v=oddInverse(x[i]/w)
        for(let k=i;k<n;k++)x[k]*=v
        ;[piv[i],x]=[x,piv[i]]
        if(!x)break
      }
      const q=x[i]/piv[i][i]
      for(let k=i;k<n;k++)x[k]-=q*piv[i][k]
    }
  }
  for(let i=0;i<n;i++)assert(piv[i]?.[i])
  for(const row of rows){
    const x=row.slice()
    for(let i=0;i<n;i++)if(x[i]){
      const q=x[i]/piv[i][i]
      assert(Number.isInteger(q))
      for(let k=i;k<n;k++)x[k]-=q*piv[i][k]
    }
    assert(!x.some(Boolean))
  }
  return piv
}
// At each precision remove all unit pivots, then divide the residual
// matrix by two. The number of removed pivots is the multiplicity.
function smith(basis,expected){
  let a=basis.map(x=>Uint16Array.from(x)),vals=[]
  for(let v=0;a.length;v++){
    assert(v<16)
    const rest=[]
    for(const x of a){
      const j=x.findIndex(z=>z&1)
      if(j<0){rest.push(x);continue}
      vals.push(v)
      const u=oddInverse(x[j])
      for(const y of a)if(y!==x && y[j]){
        const q=y[j]*u&65535
        for(let k=0;k<y.length;k++)y[k]-=q*x[k]
      }
    }
    a=rest.map(x=>x.map(z=>z/2))
  }
  assert.deepEqual(vals,expected)
  return vals.reduce((x,y)=>x+y,0)
}
for(const t of [511,495,383,510,382,351,367,319,381,506,494,254,238]){
  const {raw,edges,n,arr,sheets}=read(t+"-rows")
  const {H,G,sn,levels,rho,u,d}=read(t+"-smith")
  const f=edges.length
  assert.equal(raw.length,arr.N*sheets.length)
  const b=span(raw.map(row=>{
    const a=new Uint16Array(n)
    for(let k=0;k<row.length;k+=2)a[row[k]]=row[k+1]
    return a
  }),n)
  for(let j=0;j<f;j++)assert.equal(b[j][j],1)
  assert.deepEqual(b.slice(f).map(x=>Array.from(x.slice(f))),H)
  assert.equal(smith(H,sn),u)
  // The trace of the averaging projection is the invariant rank.
  let trace=0
  for(let subset=0;subset<8;subset++)for(let i=1;i<=H.length;i++){
    let k=i
    for(let j=0;j<3;j++)if(subset>>j&1)k=Math.sign(k)*G[j][Math.abs(k)-1]
    if(Math.abs(k)===i)trace+=Math.sign(k)
  }
  assert.equal(trace,8*rho)
  const diffs=G.flatMap(g=>H.map(r=>Uint16Array.from(g,
    (k,i)=>Math.sign(k)*r[Math.abs(k)-1]-r[i])))
  const indices=[]
  assert.equal(levels.length,4)
  for(const [i,{j,basis,val}] of levels.entries()){
    assert.equal(j,i+1)
    const rows=diffs.concat(H.map(r=>Uint16Array.from(r,z=>z*2**j)))
    assert.deepEqual(span(rows,H.length).map(x=>Array.from(x)),basis)
    indices.push(smith(basis,val))
  }
  assert.deepEqual(indices.map((x,i)=>x-u-(i+1)*rho),d)
  console.log(t,raw.length,n,"both inclusions checked",u,indices.join(),d.join())
}
