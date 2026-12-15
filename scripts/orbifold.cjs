const {readFileSync}=require("node:fs")
const {strict:assert}=require("node:assert")
const {arrange,initial,compare,grid,cells,masks,bits,lattice,data}=require("./meridians.cjs")
const wires=cells.slice().sort((i,j)=>compare(initial(grid[i]),initial(grid[j])))
assert.equal(wires.join(""),"012345678")
const events=arrange(511).ev
assert.equal(events.length,20)
assert(events.every((e,i)=>!i||compare(events[i-1].x,e.x)<0))
console.log(events.map(e=>e.b.join("")).join(" "))
if(process.argv[2]==="wires")process.exit(0)
const lean=readFileSync("PicardBrauerCert/OrbifoldCovers.lean","utf8")
const counts=[128,32,64,64,8,32,16,32,32,8,4,4]
for(const [j,T] of masks.entries()){
  const triples=data(T).ns.map(o=>bits(o.t))
  const b=2**(bits(T).length-4), t=triples.length
  const rows=lattice(T).H.map(row=>Array.from(row.slice(-b*t))
    .reduceRight((v,x)=>2n*v+BigInt(x&1),0n))
  const literal=lean.split("def rows"+T+" : List Nat := [")[1].split("]")[0]
  const cert=literal.split(",").map(x=>BigInt(x.trim()))
  assert.equal(rows.length,cert.length)
  if(process.argv[2]){
    const src=readFileSync(process.argv[2],"utf8")
    const h=src.split("def h"+T+" : List Nat := [")[1].split("]")[0]
    const offset=rows.length-b*t
    assert.deepEqual(h.split(",").map(word=>{
      let v=0n
      for(let w=BigInt(word.trim());w;w>>=16n){
        const column=Number((w&65535n)>>7n)
        if(column>=offset && (w&1n))v|=1n<<BigInt(column-offset)
      }
      return v
    }),cert)
  }
  const piv=new Map(), images=new Set()
  function insert(v){while(v){
    const p=v&-v
    if(!piv.has(p)){piv.set(p,v);break}
    v^=piv.get(p)
  }}
  rows.forEach(insert)
  assert.equal(piv.size,b*t-t+1)
  cert.forEach(insert)
  assert.equal(piv.size,b*t-t+1)
  piv.clear()
  cert.forEach(insert)
  assert.equal(piv.size,b*t-t+1)
  for(let s=0;s<512;s++){
    const bit=i=>(s>>i)&1
    const code=triples.map(([x,y,z])=>2*bit(y)+(bit(x)^bit(z)))
    images.add(code.map(u=>u^code[0]).join(""))
  }
  assert.equal(images.size,counts[j])
  console.log(T,piv.size,images.size)
}
