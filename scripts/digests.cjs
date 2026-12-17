// Extract source text up to the proof delimiter. Verify the name inventory
// against the kernel axiom report, including each enclosing namespace.
const fs = require('node:fs'), assert = require('node:assert/strict')
const read = f => fs.readFileSync(f,'utf8')
const report = read('evidence/axiom_report.txt')
assert(!/sorryAx|ofReduceBool|ofTrustCompiler/.test(report))
const profiles = ['none','propext','propext, Quot.sound','propext, Classical.choice, Quot.sound']
const names = new Map()
for (const line of report.trim().split('\n')) {
  const [,name,profile] = line.trim().match(/^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])$/)
  assert(!names.has(name))
  const i = profiles.indexOf(profile||'none')
  assert(i>=0)
  names.set(name,i)
}
assert.equal(names.size,433)
const summary = ['AxiomCheck.lean / axiom_report.txt. Exact profiles in column order',
  ...profiles.map((p,i)=>'  '+(i+1)+'  '+p),'Module | declarations | 1 2 3 4']
const digest = ['Lean 4.36.0. Selected definitions and theorem statements, without proofs.',
  'For all 433 signatures see lean_signatures_part1.txt and lean_signatures_part2.txt.',
  'For geometric hypotheses and input provenance see VERIFICATION_MAP.md.']
const all = [], totals = profiles.map(()=>0)
for (const [file,count,defs] of [
  ['Picard9of9',388,'traceAt checkRecord charRow charTotals'],
  ['BrauerManin',24,'curves blocks act row spanRank'],
  ['OrbifoldCovers',16,'equalBlocks pivots check'],
  ['MainTheorems',5,'columnSum curveSigns ranks agrees']
]) {
  const src = read('lean/picard-brauer-cert/PicardBrauerCert/'+file+'.lean')
  const ns = src.match(/^namespace (.+)$/m)[1]
  const header = '\n'+file+'.lean  /  '+ns
  digest.push(header)
  for (const def of defs.split(' ')) {
    const start = src.indexOf('\ndef '+def+' ')+1
    assert(start>0)
    digest.push(src.slice(start).split(/\n(?=\S|\n)/)[0])
  }
  const statements = src.match(/^theorem [\s\S]*?(?=\s*:=\s*(?:by\b|lower\b|⟨noFixed))/gm)
  assert.equal(statements.length,count)
  assert.equal(src.match(/^(?:theorem|lemma) /gm).length,count)
  const counts = profiles.map(()=>0)
  for (const s of statements) {
    const key = s.split(' ')[1].trim(), name = ns+'.'+key
    assert(names.has(name),name)
    const i = names.get(name)
    counts[i]++
    totals[i]++
    names.delete(name)
    all.push({header,s})
    if (!/^(bits|part|tr)\d+_|^(rank|nodes)(?!511)\d+$/.test(key)) digest.push(s)
  }
  summary.push(file+' | '+count+' | '+counts.join(' '))
}
assert.equal(names.size,0)
summary.push('All | 433 | '+totals.join(' '),'sorryAx 0, ofReduceBool 0, ofTrustCompiler 0')
function write(file,lines,max=20000) {
  const text = lines.join('\n')+'\n'
  assert(Buffer.byteLength(text)<max,file)
  if (process.argv[2]===file) process.stdout.write(text)
}
write('axiom_summary',summary,18000)
write('lean_statements_digest',digest)
for (const [j,part] of [all.slice(0,217),all.slice(217)].entries()) {
  const lines = ['Part '+(j+1)+' of 2. '+part.length+' of 433 signatures in source order. Proofs omitted.']
  let prev
  for (const {header,s} of part) {
    if (header!==prev) lines.push(header)
    lines.push(s)
    prev=header
  }
  write('lean_signatures_part'+(j+1),lines)
}
assert(['axiom_summary','lean_statements_digest','lean_signatures_part1','lean_signatures_part2'].includes(process.argv[2]))
