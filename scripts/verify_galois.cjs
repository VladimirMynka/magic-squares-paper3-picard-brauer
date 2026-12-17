// Run from the export root after lake build. Evaluate the actual Lean
// definitions (including the auxiliary mask, which has no rank theorem).
const assert = require('node:assert/strict')
const fs = require('node:fs')
const pkg = 'lean/picard-brauer-cert'
const source = fs.readFileSync(pkg+'/PicardBrauerCert/BrauerManin.lean','utf8')
const family = JSON.parse(source.match(/^def family := (.*)$/m)[1])
const masks = [...family,238]
assert.equal(new Set(masks).size,13)
const input = `import PicardBrauerCert.MainTheorems
open PicardBrauerCert.Brauer
set_option maxRecDepth 100000
#eval show IO Unit from do
  IO.println (toString ((small ++ big).map fun p => p.1 :: p.2))
  IO.println (toString (triples.map inc))
  IO.println (toString (inputs.map Prod.fst))
  IO.println (toString (PicardBrauerCert.Picard.splitLines.map fun ls =>
    ls.map fun v => [v.1,v.2.1,v.2.2]))
  for t in family ++ [238] do
    IO.println (toString (curves t))
    IO.println (toString (blocks t))
    IO.println (toString (row t))
    IO.println (toString ([1,2,4].map (act t)))
`
const output = require('node:child_process').execFileSync('lake',['env','lean','--stdin'],
  {cwd:pkg,input,encoding:'utf8'}).trim().split('\n').map(s=>JSON.parse(s))
const entries = output.shift(), triples = output.shift()
const reps = output.shift(), lines = output.shift()
const read = name => JSON.parse(require('node:zlib').gunzipSync(
  fs.readFileSync('evidence/matrices/'+name+'.json.gz')))
const range = n => Array.from({length:n},(_,i)=>i)
const bits = n => range(9).filter(i=>n>>i&1)
const sign = (a,b) => bits(a&b).length%2 ? -1 : 1
const hist = xs => range(8).map(i=>xs.filter(x=>x===i).length)
const grid = range(9).map(i=>[1,Math.floor(i/3)-1,i%3-1])
const dot = (a,b) => a.reduce((s,x,i)=>s+x*b[i],0)
// Identify the actual geometric slots, especially the two equal-character
// axes of 6o and 6p. Use the first symmetry carrying the representative to r.
const cross = ([a,b,c],[x,y,z]) => [b*z-c*y,c*x-a*z,a*y-b*x]
function transform([m,x,y],h) {
  if (h&1) [x,y]=[y,x]
  return [m,h&2?-x:x,h&4?-y:y].map(z=>z||0)
}
function identify({r,L,h},slot) {
  if (bits(r).length===4) {
    const [a,b,c,d] = bits(r).map(i=>grid[i])
    assert.deepEqual(L,cross(cross(a,b),cross(c,d)).map(x=>x||0))
    return
  }
  const move = (q,z) => bits(q).reduce((m,i)=>{
    const [,x,y] = transform(grid[i],z)
    return m | 1<<(4+3*x+y)
  },0)
  const rep = reps.findIndex(q=>range(8).some(z=>move(q,z)===r))
  assert(rep>=0)
  assert.equal(h,range(8).find(z=>move(reps[rep],z)===r))
  if (r===495) assert.deepEqual(L,[[1,0,0],2,3][slot])
  else if (reps[rep]===238 && slot===3) assert.equal(L,1)
  else assert.deepEqual(L,transform(lines[rep][slot],h))
}
function cls(n) {
  assert(n && Number.isSafeInteger(n))
  let k = +(n<0)
  n = Math.abs(n)
  for (const p of [2,3]) while (n%p===0) { n/=p; k^=p===2?2:4 }
  assert(Number.isInteger(Math.sqrt(n)))
  return k
}
// Restrict every branch to the line or parametrized conic. The class
// of the product is that of its leading coefficient (square splitting).
function curve({r,L,h}) {
  let basis
  if (Array.isArray(L)) {
    const [a,b,c] = L
    basis = c ? [[c,0,-a],[0,c,-b]] : b ? [[b,-a,0],[0,0,b]] : [[0,1,0],[0,0,1]]
  } else if (L===1) {
    assert([0,2].includes(h))
    const z = h===2?-1:1
    basis = [[6,6*z,3],[-6,-6*z,-6],[2,z,2]]
  } else {
    assert([2,3].includes(L) && r===495)
    const z = L===2?1:-3
    basis = [[1,1,0],[0,0,2],[z,-z,0]]
  }
  return cls(bits(r).reduce((a,i)=>a*basis.map(v=>dot(v,grid[i])).find(Boolean),1))
}
function image(g,i) { return Math.sign(i)*g[Math.abs(i)-1] }
function stable(H,g) {
  // Upper triangular pivots in Z/65536. Every transformed row must
  // reduce to zero. The reverse inclusion follows from involutivity.
  for (const r of H) {
    const v = Uint16Array.from(g,k=>Math.sign(k)*r[Math.abs(k)-1])
    for (let i=0;i<v.length;i++) if (v[i]) {
      const q = v[i]/H[i][i]
      assert(Number.isInteger(q))
      for (let j=i;j<v.length;j++) v[j]-=q*H[i][j]
    }
    assert(!v.some(Boolean))
  }
}
console.log('Geometric -> Lean coordinates (one-based). Plane 1. Curve list below.')
console.log('Exceptional labels unchanged within each block (triple mask:size).')
console.log('Generators i,sqrt2,sqrt3. Exact signed conjugacy, relations and H stability mod 65536.')
console.log('Multiplicities in square-class order 1,-1,2,-2,3,-3,6,-6.')
for (const T of masks) {
  const [curves,blocks,row,acts] = output.splice(0,4)
  const {arr,sheets,ns,cs,C,edges,n,raw} = read(T+'-rows')
  const {H,G,sn,rho} = read(T+'-smith')
  assert.deepEqual(sheets,range(1<<bits(T).at(-1)).filter(s=>(s&T)===s))
  assert.equal(C.length,cs.length)
  const keys = entries.filter(([r])=>(T&r)===r).flatMap(([r,...ks])=>ks.map((_,j)=>r+'/'+j))
  const perm = [1], chars = [0]
  for (const [j,c] of cs.entries()) {
    const slot = cs.slice(0,j).filter(x=>x.r===c.r).length
    if (j) assert(cs[j-1].r<=c.r)
    identify(c,slot)
    const k = curve(c), index = keys.indexOf(c.r+'/'+slot)
    assert(index>=0)
    assert.equal(k,c.k)
    assert.equal(k,curves[index+1])
    perm.push(index+2)
    chars.push(k)
  }
  assert.equal(chars.length,curves.length)
  assert.equal(curves[0],0)
  const actions = [1,2,4].map(z=>chars.map((k,i)=>sign(k,z)*(i+1)))
  const labels = [], nodeChars = []
  assert.deepEqual(ns.map(x=>x.t),triples.filter(t=>(t&T)===t))
  assert.equal(ns.length,blocks.length)
  for (const [j,{t,g,chars:stored}] of ns.entries()) {
    const event = arr.ev.find(e=>e.t===t)
    const P = event.P
    assert.deepEqual(bits(511).filter(i=>dot(P,grid[i])===0),bits(t))
    const [base,...other] = bits(T^t)
    const ratios = other.map(i=>cls(dot(P,grid[i])*dot(P,grid[base])))
    assert.deepEqual(ratios,g)
    assert.deepEqual(ratios,blocks[j])
    const offset = perm.length, ids = range(2**ratios.length)
    const spectrum = ids.map(x=>bits(x).reduce((a,i)=>a^ratios[i],0))
    assert.deepEqual(spectrum,stored)
    nodeChars.push(...spectrum)
    labels.push(t+':'+ids.length)
    perm.push(...ids.map(x=>offset+x+1))
    for (const [b,action] of actions.entries()) {
      const shift = ratios.reduce((s,k,i)=>s+(((k>>b)&1)<<i),0)
      action.push(...ids.map(x=>offset+1+(x^shift)))
    }
  }
  assert.equal(n-edges.length,H.length)
  for (const [i,r] of H.entries()) {
    assert.equal(r.length,H.length)
    assert(r[i]>0 && !(r[i]&(r[i]-1)))
    assert(r.slice(0,i).every(x=>x===0))
  }
  assert.deepEqual(perm.slice().sort((x,y)=>x-y),range(H.length).map(x=>x+1))
  assert.deepEqual(actions,G)
  // Tie the ambient labels to the actual trailing entries of every raw row.
  const exceptional = new Map()
  let start = chars.length
  for (const {t,chars:block} of ns) {
    const [b,...rest] = bits(T^t), off = start
    exceptional.set(arr.ev.find(e=>e.t===t).off+3,s=>off+rest.reduce(
      (v,i,j)=>v+((((s>>b)^(s>>i))&1)<<j),0))
    start+=block.length
  }
  assert.equal(raw.length,arr.N*sheets.length)
  for (const [i,r] of raw.entries()) {
    const s = sheets[i%sheets.length], j = Math.floor(i/sheets.length)
    const v = new Uint16Array(H.length)
    v[0] = +(j===0)
    cs.forEach(({r},k)=>v[k+1]=sign(r,s)*C[k][j])
    if (exceptional.has(j)) v[exceptional.get(j)(s)]=1
    for (let k=0;k<r.length;k+=2) if (r[k]>=edges.length) {
      const col = r[k]-edges.length
      assert.equal(v[col],r[k+1])
      v[col]=0
    }
    assert(!v.some(Boolean))
  }
  for (const [b,g] of actions.entries()) {
    let offset = 0
    const lean = acts[b].flatMap(block=>{
      const a = block.map(x=>Math.sign(x)*(offset+Math.abs(x)))
      offset+=block.length
      return a
    })
    assert.equal(offset,H.length)
    for (const i of perm) {
      assert.equal(image(g,image(g,i)),i)
      for (const h of actions) assert.equal(image(g,image(h,i)),image(h,image(g,i)))
      assert.equal(image(perm,image(g,i)),image(lean,image(perm,i)))
    }
    stable(H,g)
  }
  assert(Math.max(...sn)<16)
  const traces = range(8).map(z=>perm.reduce((a,i)=>{
    const x = bits(z).reduce((u,b)=>image(actions[b],u),i)
    return a+(Math.abs(x)===i?Math.sign(x):0)
  },0))
  const mult = range(8).map(k=>traces.reduce((a,v,z)=>a+v*sign(k,z),0)/8)
  assert.deepEqual(mult,hist(chars.concat(nodeChars)))
  assert.deepEqual(row,[hist(chars),hist(nodeChars),mult,[H.length,rho,chars.length-hist(chars)[0]]])
  assert.equal(mult[0],rho)
  if (family.includes(T)) {
    const literal = source.match(new RegExp('theorem rank'+T+' : row '+T+' = (\\[.*\\]) ∧'))[1]
    assert.deepEqual(row,JSON.parse(literal))
  }
  console.log(T,'rank',H.length,'multiplicities',mult.join(),'blocks',labels.join()||'none')
  console.log('  curves',perm.slice(1,chars.length).join())
}
assert.equal(output.length,0)
