const fs=require("node:fs"), assert=require("node:assert/strict")
const src=fs.readFileSync(0)
assert.equal(require("node:crypto").createHash("sha256").update(src).digest("hex"),
 "2c262f22a83d73d30d3f97483290eaf2ae2ad1f61c099f838403ab78cd4c9d80")
const lean=fs.readFileSync(process.argv[2],"utf8")
const compact=src.toString().replace(/\s/g,"")
const C=compact.slice("Comps:=[[".length,-3).split("],[")
assert.equal(compact,"Comps:=[["+C.join("],[")+"]];")
assert(C.every(x=>!/[;\[\]]/.test(x)))
assert.equal(C.length,948)
const chars="abcdmefgh", rad=[1,-1,2,-2,3,-3,6,-6]
const binomials=[]
function parse(c,index) {
 return c.split(",").map((l,eq)=>{
   const parts=l.match(/[+-]?(?:\([^()]+\)|[^()+-])+/g)
   assert.equal(parts.join(""),l)
   const terms=parts.map(part=>{
     const t=/^[+-]/.test(part)?part:"+"+part
     let n=t[0]=="-"?-1:1, d=1, r=0, xs=[], bin=null
     const factors=t.slice(1).match(/\([^()]+\)|[^*()]+/g)
     assert.equal(factors.join("*"),t.slice(1))
     for(let x of factors){
       if(/^\d+(\/\d+)?$/.test(x)){let [a,b]=x.split("/");n*=+a;d*=+(b||1)}
       else if(x.startsWith("(")){
         assert(!bin && index>=801)
         assert.match(x,/^\(-?(2\*)?(sqrt2\*i|sqrt3(\*i|\*sqrt2)?)[+-][1-4]\)$/)
         bin=x
         binomials.push([index+1,eq+1,x])
       }
       else if(["i","sqrt2","sqrt3"].includes(x)){
         const bit={i:1,sqrt2:2,sqrt3:4}[x]
         assert(!(r&bit));r|=bit
       }else {assert.match(x,/^[abcdmefgh](\^[234])?$/)
         xs.push(...Array(+(x[2]||1)).fill(chars.indexOf(x[0])))}
     }
     assert(n && d>0 && Number.isSafeInteger(n) && Number.isSafeInteger(d))
     return [n,d,r,xs.sort(),bin]
   })
   assert.equal(new Set(terms.map(t=>t[3].join())).size,terms.length)
   const D=terms.reduce((a,t)=>a*t[1],1)
   return terms.map(([n,d,r,x,bin])=>{
     assert(Number.isSafeInteger(n*D) && D%d===0)
     return [n*D/d,r,x,bin]
   })
 })
}
const rec=C.map(parse)
const equations=rec.flat(), terms=equations.flat()
assert(equations.every(l=>l.every(t=>t[2].length===l[0][2].length && t[2].length>0)))
assert(rec.slice(0,801).every(c=>c.every(l=>l.every(t=>!t[3]))))
const originals=src.toString().match(/\([^()]*\)/g)
assert.deepEqual(originals.map(x=>x.replace(/\s/g,"")),binomials.map(t=>t[2]))
assert.deepEqual(terms.filter(t=>t[3]).map(t=>t[3]),binomials.map(t=>t[2]))
const mask=t=>t[2].reduce((a,k)=>a^(1<<k),0)
const union=c=>c.reduce((a,l)=>l.reduce((b,t)=>b|(mask(t)^mask(l[0])),a),0)
const M=JSON.parse(lean.split("def supports : List Nat := ")[1].split("]\n")[0]+"]")
assert.deepEqual(rec.slice(416).map(union),M)
function norm(c,m) {
 assert(c.every(l=>l.every(t=>!t[3])))
 return JSON.stringify(c.map(l=>l.map(([a,b,x],i)=>{
    const parity=((mask(l[i])^mask(l[0]))&m).toString(2).split("1").length-1
    return [a*Math.sign(l[0][0])*(-1)**parity,b,x]
 })))
}
const keys=rec.map(c=>c.some(l=>l.some(t=>t[3]))?null:norm(c,0))
const orbits=[]
function orbit(i,ids){
 orbits.push([i,ids])
 const o=new Set(Array.from({length:256},(_,m)=>norm(rec[i-1],m)))
 assert.equal(o.size,ids.length)
 assert.deepEqual(new Set(ids.map(k=>keys[k-1])),o)
}
const seq=(a,n,d=1)=>Array.from({length:n},(_,i)=>a+i*d)
for(const i of [417,505,506,507,508,509,510,511,473,769]){
 orbit(i,seq(i,i==473||i==769?32:16,i>=505&&i<=511?7:1))
 if(i==417)for(let l of rec[416])if(l[0][2].length==1)l.unshift(l.pop())
 const data="["+rec[i-1].map(l=>"["+l.map(([a,r,x])=>"("+a+","+r+",["+x+"])")+"]")+"]"
 const block=lean.split("def records : List Datum := [")[1].split("\ndef radMul")[0]
 const datum=block.split("\n  ("+i+",[[")[1].split("\n  (")[0]
 assert(datum.replace(/\s/g,"").endsWith(data+(i==769?")]":"),")))
}
const grid=[7,0,5,2,4,6,3,8,1].map(k=>[1,Math.floor(k/3)-1,k%3-1])
const lines=[[0,1,0],[0,0,1],[0,2,1],[0,1,2],[0,2,-1],[0,1,-2],[0,1,-1],[0,1,1],
 [2,0,-1],[2,-1,0],[2,0,1],[2,1,0],[2,1,1],[2,1,-1],[2,-1,1],[2,-1,-1],
 [3,-1,-1],[3,1,1],[1,0,0],[1,0,1],[1,-1,0],[1,0,-1],[1,1,0],
 [1,-1,-1],[1,1,-1],[1,1,1],[1,-1,1],[3,1,-1],[3,-1,1],
 [3,1,0],[3,0,1],[3,-1,0],[3,0,-1]]
let i=1
for(let [a,b,c] of lines){
 const v=grid.map(([_,s,t])=>c?[c-t*a,c*s-t*b]:b?[b-s*a,b*t]:[s,t])
 const nz=v.map(([x,y])=>!!(x||y))
 let parent=seq(0,9), find=k=>parent[k]==k?k:find(parent[k])
 for(let l of rec[i-1]){
   if(l[0][2].length==2){
     assert(l.every(([n,r,[x,y]])=>!r&&x==y))
     for(let h of [0,1]) assert(l.reduce((z,[n,r,[k]])=>z+n*v[k][h],0)==0)
   }else{
     assert(l.every(t=>t[2].length==1))
     const x=l[0][2][0]
     if(l.length==1){assert(!nz[x]);continue}
     assert.equal(l.length,2)
     const y=l[1][2][0]
     assert(nz[x]&&nz[y]&&find(x)!=find(y))
     parent[find(x)]=find(y)
     for(let h of [0,1]){
       let [u,w]=l.map(([n,r,[k]])=>n*n*rad[r]*v[k][h]);assert(u==w)
     }
   }
 }
 for(let x=0;x<9;x++) for(let y=0;y<x;y++) if(nz[x]&&nz[y])
   assert.equal(find(x)==find(y),v[x][0]*v[y][1]==v[x][1]*v[y][0])
 let n=2**nz.filter((q,k)=>q&&find(k)!=k).length
 orbit(i,seq(i,n));i+=n
}
assert.equal(i,417)
assert.equal(binomials.length,112)
if(process.argv[3]==="--audit"){
 const chosen=orbits.slice(0,10), ids=chosen.flatMap(x=>x[1])
 assert.equal(new Set(ids).size,192)
 assert(ids.every(k=>k>=417&&k<=801))
 assert.equal(orbits.length,43)
 console.log("Comps.m SHA-256",require("node:crypto").createHash("sha256").update(src).digest("hex"))
 console.log(C.length,"records,",equations.length,"homogeneous equations,",terms.length,"distinct terms within equations")
 console.log("Exact reassembly after whitespace removal. Rational factors have positive denominator.")
 console.log("Variables abcdmefgh, exponents 1 to 4. Distinct radicals i,sqrt2,sqrt3 use bits 1,2,4.")
 console.log("Radicands by product mask",rad.join(),"(coefficient encoding, no minimal-field inference).")
 console.log("1..416 lines, 33 complete sign orbits. 1..416 and 417..801 each have zero binomials.")
 console.log("417..801 selected orbits checked against Picard9of9.records, total",ids.length)
 for(const [k,l] of chosen) console.log(" representative",k,"size",l.length)
 console.log("417..948 parity unions equal Picard9of9.supports,",M.length,"entries.")
 console.log("802..948 preserve",binomials.length,"binomials verbatim apart from whitespace. See records.json for locations.")
 console.log(String(/^\(-?(2\*)?(sqrt2\*i|sqrt3(\*i|\*sqrt2)?)[+-][1-4]\)$/))
 console.log("A nonzero rational plus a nonzero multiple of an irrational or nonreal radical cannot vanish.")
 console.log("Only monomial parity uses these terms. No substitution by 1 or ideal equivalence is assumed.")
 for(const x of [...new Set(binomials.map(t=>t[2]))].sort())
   console.log(x,binomials.filter(t=>t[2]===x).length)
}else if(typeof module!=="undefined" && require.main===module)
 console.log(JSON.stringify({orbits,parityUnions:M,records:C.length,lineRecords:i-1,supports:M.length,
  parenthesized:binomials.length,binomials},null,2))
