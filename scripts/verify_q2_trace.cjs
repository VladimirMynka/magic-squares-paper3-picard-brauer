// Q2. Work in the quotient forgetting the identity strand 4.
// Each affine map is y -> s*y + v. No calls to the wiring generator.
const assert = require('node:assert/strict')
const fs = require('node:fs')
const table = {
  '678':[-2,-4,-2,0], '35':[0,0], '012':[2,4,2,0], '38':[6,6], '05':[2,2],
  '37':[4,4], '08':[-4,-4], '15':[0,0], '07':[-4,-4], '18':[4,4],
  '036':[0,0,0,0], '17':[4,4], '258':[4,4,0,0], '16':[0,0], '27':[-4,-4],
  '57':[4,4], '26':[0,0], '13':[0,0], '56':[2,2], '23':[2,2],
  '345':[0,0,0,0], '048':[-4,0,-4,-4], '147':[4,0,4,4], '246':[0,0,0,0]
}
// Intersect the actual retained lines and order the blocks by the
// chart abscissa. A set of concurrent lines contributes a single block.
function crossings(T) {
  const ids = Array.from({length:9},(_,i)=>i).filter(i=>T>>i&1)
  const form = i => [Math.floor(i/3)-1,i%3-1]
  const events = []
  for (const i of ids) for (const j of ids) if (i<j) {
    const [u,v] = form(i), [w,z] = form(j)
    const m = u*z-v*w, s = v-z, d = w-u
    const b = ids.filter(k=>{
      const [x,y] = form(k)
      return m+x*s+y*d===0
    })
    if (i!==b[0] || j!==b[1]) continue
    const den = 27068*d-404*m-67*(101*s-m)
    assert(den)
    events.push({b,P:[m,s,d],num:268*(101*s-m)*Math.sign(den),den:Math.abs(den)})
  }
  const cmp = (a,b)=>a.num*b.den-b.num*a.den
  events.sort(cmp)
  assert(events.every((e,i)=>!i||cmp(events[i-1],e)<0))
  return events
}
const word = a => a.map(x=>x.id).join('')
const fmt = a => word(a)+'('+a.map(x=>x.v)+')'
const mul = (a,b) => ({s:a.s*b.s,v:a.v+a.s*b.v})
const inv = x => ({s:x.s,v:-x.s*x.v})
const product = a => a.reduce(mul,{s:1,v:0})
const conjugate = (x,y) => ({...mul(mul(x,y),inv(x)),id:y.id})
function exchange(a,j,positive) {
  const [x,y] = a.slice(j,j+2)
  a.splice(j,2,...(positive?[conjugate(x,y),x]:[y,conjugate(inv(y),x)]))
}
function half(a,tangent,log) {
  // Positive reversal conjugates each strand by its original prefix.
  const b = a.map((x,i)=>conjugate(product(a.slice(0,i)),x)).reverse()
  if (tangent) {
    if (log) console.log('  pure',fmt(b))
    const j = word(b).indexOf(tangent), k = word(b).search(/[ab]/)
    assert.equal(Math.abs(j-k),1)
    exchange(b,Math.min(j,k),true)
  }
  assert.deepEqual(product(b),product(a))
  return b
}
function slide(a,enter) {
  for (const id of enter?'0512':'8756') {
    const j = word(a).indexOf(enter?id+'ab':'ab'+id)
    assert(j>=0)
    exchange(a,enter?j:j+1,true)
    const mid = fmt(a)
    exchange(a,enter?j+1:j,false)
    console.log('  slide',id,'+',mid,'-',fmt(a))
  }
}
console.log('Q2 sheet zero. 4 acts identically and is suppressed in words.')
console.log('Block | incoming > transported > return | response in index order (+ exceptional) | continued word')
for (const T of [495,511]) {
  const {arr,C,cs} = JSON.parse(require('node:zlib').gunzipSync(
    fs.readFileSync('evidence/matrices/'+T+'-rows.json.gz')))
  const col = C[cs.findIndex(x=>x.r===495 && x.L===3)]
  const a = [...'01a2356b78'].map(id=>/[ab]/.test(id)?{id,v:1,s:1}:{id,v:0,s:-1})
  console.log(T,'start',fmt(a),'infinity',product(a).v)
  assert.equal(product(a).v,2)
  const out = [2]
  assert.equal(arr.ev.length,20)
  const ordered = crossings(T)
  assert.equal(ordered.length,20)
  for (const [i,e] of ordered.entries()) {
    assert.deepEqual(e.b,arr.ev[i].b)
    const expectedSide = i<5?-1:i<18?0:1
    const gap = [-12081,30541].map(x=>10000*e.num-x*e.den)
    assert(gap.every(x=>Math.abs(x)>e.den))
    assert.equal(gap[0]<0?-1:gap[1]>0?1:0,expectedSide)
    const key = e.b.join(''), real = key.replace('4','')
    if (real==='37') slide(a,true)
    if (real==='56') slide(a,false)
    const [m,s,d] = e.P
    let ids = real, tangent
    if (m*m-s*s+3*d*d===0) {
      ids += (6767*m-67*s+303*d)*(27068*d-404*m-67*(101*s-m))<0?'a':'b'
      tangent = [...real].find(i=>m*(Math.floor(i/3)-1)===-s && m*(i%3-1)===3*d)
    }
    const j = a.findIndex(x=>ids.includes(x.id))
    const b = a.slice(j,j+ids.length)
    assert.deepEqual([...word(b)].sort(),[...ids].sort())
    const c = half(b,tangent,true), back = half(c,tangent,false)
    const delta = id => back.find(x=>x.id===id).v-b.find(x=>x.id===id).v
    for (const id of ids.match(/[ab]/g)||[]) assert.equal(delta(id),0)
    const response = [...key].map(id=>id==='4'?0:delta(id))
    if (key.length===3) response.push(product(b).s===1?2*product(b).v:0)
    assert.deepEqual(response,table[key])
    assert.equal(out.length,arr.ev[i].off)
    out.push(...response)
    a.splice(j,b.length,...c)
    if (real==='05') assert.equal(fmt(a),'2150ab8376(2,2,2,2,1,1,2,0,-2,0)')
    if (real==='26') assert.equal(fmt(a),'ab87562130(1,1,2,2,0,0,0,0,0,0)')
    if (real==='13') assert.equal(fmt(a),'ab87562310(1,1,2,2,0,0,0,0,0,0)')
    console.log(key,fmt(b),'>',fmt(c),'>',fmt(back),'|',response.join(),'|',fmt(a))
  }
  assert.deepEqual(out,col)
  assert.equal(product(a).v,2)
}
