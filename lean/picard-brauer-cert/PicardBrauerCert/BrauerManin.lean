
/-! Finite certificate for the integral calculation. The surface and the interpretation of
the lattices and Hilbert symbols are in the accompanying manuscript. -/
namespace PicardBrauerCert.Brauer
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev V := Int × Int × Int
def grid : List V :=
  ([-1,0,1] : List Int).flatMap fun i => [-1,0,1].map fun j => (1,i,j)
def sel (r : Nat) := (List.range 9).filter (fun i => r.testBit i)
def ls (r : Nat) := (sel r).map fun i => grid[i]!
def dot (u v : V) : Int := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2
def cross (u v : V) : V :=
  (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
def mask (l : List Nat) := (l.map (2^·)).sum
def triples : List V :=
  [(1,1,0),(1,0,1),(0,1,-1),(0,0,1),(0,1,1),(1,0,-1),(0,1,0),(1,-1,0)]
def inc (p : V) := mask ((List.range 9).filter fun i => dot p grid[i]! == 0)
def sub (a b : Nat) : Bool := a &&& b == a
def family := [511,495,383,510,382,351,367,319,381,506,494,254]
def rad : List Int := [1,-1,2,-2,3,-3,6,-6]
def cls (a : Int) := rad.findIdx fun d => a*d > 0 && Nat.sqrt (a*d).toNat ^ 2 == (a*d).toNat
def orbit (r : Nat) := ((List.range 8).map (fun k => mask ((sel r).map fun i =>
  let x := if k.testBit 0 then i%3 else i/3
  let y := if k.testBit 0 then i/3 else i%3
  3*(if k.testBit 1 then 2-x else x)+(if k.testBit 2 then 2-y else y)))).eraseDups

-- Joining the first pair to the last. Leading coefficients on that line.
def lead (l u : V) : Int :=
  let (a,b,c) := l
  let (_,s,t) := u
  let (x,y) := if c != 0 then (c-t*a,c*s-t*b)
              else if b != 0 then (b-s*a,b*t) else (s,t)
  if x != 0 then x else y
def four (r : Nat) :=
  let u := ls r
  let l := cross (cross u[0]! u[1]!) (cross u[2]! u[3]!)
  cls ((u.map (lead l)).prod)
def small := ((List.range 512).filter fun r => (sel r).length == 4 &&
  !(triples.any fun p => sub (inc p) r)).map fun r => (r,[four r])
-- Picard table, sign bits in order -1,2,3.
def inputs : List (Nat × List Nat) :=
  [(500,[3]),(380,[]),(469,[0]),(504,[0,1]),(492,[]),(476,[0]),(444,[]),
   (252,[0]),(442,[0]),(485,[3]),(365,[0,1]),(490,[0,5]),(378,[0,4]),
   (462,[0]),(350,[0,0,2]),(238,[0,0,1,4]),(383,[]),(255,[]),(495,[0,1,4])]
def big := inputs.flatMap fun (r,l) => (orbit r).map fun t => (t,l)
def curves (t : Nat) := 0 :: ((small ++ big).flatMap fun (r,l) => if sub r t then l else [])
def blocks (t : Nat) := (triples.filter (fun p => sub (inc p) t)).map fun p =>
  let a := (ls (t-inc p)).map fun v => cls (dot p v)
  a.tail.map fun k => k ^^^ a.head!
def nodeChars (a : List Nat) : List Nat :=
  a.foldl (fun u i => u ++ u.map (· ^^^ i)) [0]
def nodes (t : Nat) := (blocks t).flatMap nodeChars
def hist (l : List Nat) := (List.range 8).map fun i => l.count i
def oddDot (g k : Nat) : Bool := (sel (g &&& k)).length % 2 == 1
def shift (a : List Nat) (g : Nat) :=
  mask ((List.range a.length).filter fun i => oddDot g a[i]!)
-- Signed, one-based row numbers of the nonzero entries, per block.
def act (t g : Nat) : List (List Int) :=
  let c := curves t
  ((List.range c.length).map fun i => if oddDot g c[i]! then -(Int.ofNat (i+1)) else ↑(i+1)) ::
  ((blocks t).map fun a => (List.range (2^a.length)).map fun i => Int.ofNat ((i ^^^ shift a g)+1))
def fixed (t g : Nat) := ((act t g).map fun row =>
  ((List.range row.length).map fun i =>
    if row[i]! == ↑(i+1) then (1:Int) else if row[i]! == -(Int.ofNat (i+1)) then -1 else 0).sum).sum
def row (t : Nat) :=
  let c := curves t
  let n := nodes t
  [hist c, hist n, hist (c++n), [c.length+n.length,(c++n).count 0,c.length-c.count 0]]
theorem boundary : triples.map inc = [7,73,273,146,84,292,56,448] ∧
    small.length = 78 ∧ (small.all fun p => p.2.head! < 8) = true ∧
    (big.map Prod.fst).eraseDups.length = 93 ∧ big.length = 93 ∧
    (curves 511).length = 170 := by decide +kernel

def verify (t : Nat) (a : List Nat) : Bool :=
  (List.range 8).all fun g =>
    fixed t g == ((List.range 8).map fun i =>
       if oddDot g i then -(Int.ofNat a[i]!) else ↑(a[i]!)).sum
theorem rank511 : row 511 = [[110,9,4,12,19,8,8,0],[112,48,80,16,0,0,0,0],[222,57,84,28,19,8,8,0],[426,222,60]] ∧
    verify 511 [222,57,84,28,19,8,8,0] = true := by decide +kernel
theorem rank495 : row 495 = [[50,5,0,4,15,4,8,0],[32,0,32,0,0,0,0,0],[82,5,32,4,15,4,8,0],[150,82,36]] ∧
    verify 495 [82,5,32,4,15,4,8,0] = true := by decide +kernel
theorem rank383 : row 383 = [[46,2,2,7,5,2,4,0],[40,16,32,8,0,0,0,0],[86,18,34,15,5,2,4,0],[164,86,22]] ∧
    verify 383 [86,18,34,15,5,2,4,0] = true := by decide +kernel
theorem rank510 : row 510 = [[50,3,1,3,11,5,4,0],[36,20,20,4,0,0,0,0],[86,23,21,7,11,5,4,0],[157,86,27]] ∧
    verify 510 [86,23,21,7,11,5,4,0] = true := by decide +kernel
theorem rank382 : row 382 = [[20,0,1,2,4,2,3,0],[10,6,6,2,0,0,0,0],[30,6,7,4,4,2,3,0],[56,30,12]] ∧
    verify 382 [30,6,7,4,4,2,3,0] = true := by decide +kernel
theorem rank351 : row 351 = [[20,0,1,4,1,1,2,0],[12,4,12,4,0,0,0,0],[32,4,13,8,1,1,2,0],[61,32,9]] ∧
    verify 351 [32,4,13,8,1,1,2,0] = true := by decide +kernel
theorem rank367 : row 367 = [[19,1,0,2,4,0,4,0],[12,0,12,0,0,0,0,0],[31,1,12,2,4,0,4,0],[54,31,11]] ∧
    verify 367 [31,1,12,2,4,0,4,0] = true := by decide +kernel
theorem rank319 : row 319 = [[18,1,0,2,2,1,1,0],[14,6,10,2,0,0,0,0],[32,7,10,4,2,1,1,0],[57,32,7]] ∧
    verify 319 [32,7,10,4,2,1,1,0] = true := by decide +kernel
theorem rank381 : row 381 = [[17,1,0,2,0,0,0,0],[16,8,12,4,0,0,0,0],[33,9,12,6,0,0,0,0],[60,33,3]] ∧
    verify 381 [33,9,12,6,0,0,0,0] = true := by decide +kernel
theorem rank506 : row 506 = [[20,1,0,1,5,3,2,0],[12,8,4,0,0,0,0,0],[32,9,4,1,5,3,2,0],[56,32,12]] ∧
    verify 506 [32,9,4,1,5,3,2,0] = true := by decide +kernel
theorem rank494 : row 494 = [[22,1,0,0,9,2,4,0],[8,0,8,0,0,0,0,0],[30,1,8,0,9,2,4,0],[54,30,16]] ∧
    verify 494 [30,1,8,0,9,2,4,0] = true := by decide +kernel
theorem rank254 : row 254 = [[24,1,0,0,7,2,0,0],[12,12,0,0,0,0,0,0],[36,13,0,0,7,2,0,0],[58,36,10]] ∧
    verify 254 [36,13,0,0,7,2,0,0] = true := by decide +kernel

-- Integral 1-cocycles. Commutation with any negative generator pins down
-- the entire cocycle. Its value on this generator is free modulo 2.
theorem signCocycle (c : Nat → Int) (s : Nat → Bool) (a : Nat) (ha : s a = true)
    (comm : ∀ i j, c i + (if s i then -c j else c j) =
                   c j + (if s j then -c i else c i)) (j : Nat) :
    c j = if s j then c a else 0 := by
  have h := comm a j
  rw [ha] at h
  cases hj : s j <;> simp [hj] at h ⊢ <;> omega
theorem signQuotient (x y : Int) :
    (∃ z : Int, x-y = -2*z) ↔ x%2 = y%2 := by
  constructor
  · rintro ⟨z,h⟩
    omega
  · intro h
    exact ⟨y/2-x/2, by omega⟩
-- A permutation orbit, using a chosen transport to its origin from each point.
theorem permCocycle {I G : Type} (mul : G → G → G) (a : G → I → I)
    (f : G → I → Int) (o i : I) (g t u : G)
    (c : ∀ x y j, f (mul x y) j = f x j + f y (a x j))
    (kill : ∀ x, a x o = o → f x o = 0)
    (hi : a t o = i) (hu : a u o = a g i)
    (hh : a (mul (mul t g) u) o = o) (hh' : a (mul t g) o = a g i)
    (sq : a (mul u u) o = o) :
    f g i = f u o - f t o := by
  have h := kill _ hh
  have k := kill _ sq
  rw [c, c, hi, hh'] at h
  rw [c, hu] at k
  omega
theorem stabilizer (x e : Int) (he : e = e+e) (hx : e = x+x) : x = 0 := by omega
def coc (k g : Nat) : Int := if oddDot g k then 1 else 0
theorem basisCocycles :
    ((List.range 8).all fun k =>
      ((List.range 8).any (oddDot · k)) == (k != 0) &&
      (List.range 8).all fun g => (List.range 8).all fun h =>
        coc k (g ^^^ h) == coc k g + (if oddDot g k then -coc k h else coc k h)) = true :=
  by decide +kernel



-- Ruling norm. After scaling by the tangent point, eliminate the last
-- coefficient via d = -a-b-c, and subtract the last coordinate.
theorem ruling (a b c x y z : Int) :
    (a*(a+c)*x+a*b*y)^2 - (a*b*c*(-a-b-c))*y^2 =
    a*(a+c)*(c*(a*x^2+b*y^2+c*z^2) +
      (a*x+b*y+c*z)*(a*x+b*y-c*z)) := by grind
theorem normMult (x y z w : Int) :
    (x*z+3*y*w)^2-3*(x*w+y*z)^2 = (x^2-3*y^2)*(z^2-3*w^2) := by grind

def syms : List (Nat × Nat) := [(169,172),(163,226),(106,298),(142,394),(102,142)]
def coeff (r : Nat) :=
  let v := ls r
  (List.range 4).map fun i =>
    let u := v.eraseIdx i
    (if i%2 == 0 then 1 else -1) * dot u[0]! (cross u[1]! u[2]!)
def dp (a b : List Int) := (List.zipWith (· * ·) a b).sum
def pole (a : List Int) :=
  let u : List Int := [0,1,2,5]
  u.map fun x => dp a (u.map (· ^ 2)) - 2*dp a u*x
def checkQ (r : Nat) : Bool :=
  let a := coeff r
  let p := pole a
  let v := ls r
  let b := List.zipWith (· * ·) a (p.map (· ^ 2))
  a.prod == 12 && a.sum == 0 && dp a (v.map fun w => w.2.1) == 0 &&
  dp a (v.map fun w => w.2.2) == 0 && b.sum == 0 && b[0]!+b[2]! != 0 &&
  b.prod == 3*(2*p.prod)^2 && p.prod != 0
def atSigns (r s : Nat) :=
  let a := coeff r
  dp (List.zipWith (· * ·) a (pole a)) ((sel r).map fun i => if s.testBit i then -1 else 1)
def inv3 : Nat → Int → Nat
  | 0, _ => 9
  | n+1, x => if x%3 == 0 then inv3 n (-x/3) else if x%3 == 1 then 0 else 1
def value (p : Nat × Nat) (s : Nat) :=
  inv3 24 (atSigns p.1 s * atSigns p.2 s * atSigns p.1 0 * atSigns p.2 0)
def evalMask (p : Nat × Nat) := mask ((List.range 9).filter fun i => value p (2^i) == 1)
theorem tangents :
  (syms.all fun (u,v) => checkQ u && checkQ v) = true ∧
  syms.map (fun p => value p 0) = [0,0,0,0,0] ∧
  (syms.all fun p => (List.range 9).all fun i => value p (2^i) < 2) = true ∧
  syms.map evalMask = [45,195,360,390,238] := by decide +kernel
def spanRank (t : Nat) :=
  let a := (syms.filter fun (i,j) => sub (i ||| j) t).map evalMask
  let s := a.foldl (fun (u : List Nat) i => u ++ u.map (· ^^^ i)) [0]
  s.eraseDups.length
theorem lower : family.map spanRank = [8,8,2,4,2,1,2,1,1,2,4,2] := by decide +kernel

-- Monic rows from Picard.appendix, in order 6a..6p,
-- 8a+,8a-,8b+,8b-,8c+,8c-. The last block keeps its mixed factor.
abbrev Witness := Nat × List Int × Int
def frob : List (List Int × Witness × Witness) := [
  ([-2],(11,[1,-25,275,-1331],88),(17,[1,-19,323,-4913],544)),
  ([],(5,[1,-1,-5,125],200),(7,[1,9,63,343],1568)),
  ([1],(11,[1,-25,275,-1331],88),(17,[1,-19,323,-4913],544)),
  ([1,-1],(5,[1,-4,-10,-100,625],80),(13,[1,-36,598,-6084,28561],208)),
  ([],(5,[1,0,30,0,625],2000),(19,[1,12,38,4332,130321],438976)),
  ([1],(5,[1,-2,0,50,-625],400),(7,[1,-6,0,294,-2401],784)),
  ([],(11,[1,12,198,1452,14641],85184),(13,[1,12,182,2028,28561],140608)),
  ([1],(5,[1,-2,0,50,-625],400),(11,[1,-14,0,1694,-14641],1936)),
  ([1],(5,[1,-2,0,50,-625],400),(11,[1,-14,0,1694,-14641],1936)),
  ([-2],(13,[1,16,78,2704,28561],5408),(17,[1,-2,0,578,-83521],18496)),
  ([1,-1],(5,[1,-4,-10,-100,625],80),(13,[1,-36,598,-6084,28561],208)),
  ([1,-3],(5,[1,3,-10,50,-375,-3125],400),(11,[1,-3,-154,1694,3993,-161051],1936)),
  ([1,3],(13,[1,-23,130,1690,-50531,371293],5408),(17,[1,15,-34,578,-73695,-1419857],18496)),
  ([1],(7,[1,-3,42,-294,1029,-16807],10976),(23,[1,9,-322,7406,-109503,-6436343],1557376)),
  ([1,1,2],(5,[1,-3,-10,-50,-375,3125],60),(7,[1,-11,-14,98,3773,-16807],168)),
  ([1,1,-1,3],(7,[1,-2,-49,196,-2401,-4802,117649],84),(13,[1,-30,39,4732,6591,-856830,4826809],624)),
  ([],(11,[1,-12,198,-1452,14641],21296),(13,[1,12,182,2028,28561],140608)),
  ([],(13,[1,-7,-14,-182,-15379,371293],281216),(17,[1,-3,274,4658,-14739,1419857],5030912)),
  ([],(5,[1,0,30,0,625],2000),(19,[1,-12,38,-4332,130321],109744)),
  ([],(11,[1,-2,135,484,16335,-29282,1771561],7496192),(17,[1,14,351,4964,101439,1169294,24137569],171051008)),
  ([-1,3],(5,[1,3,-10,50,-375,-3125],400),(7,[1,11,-14,-98,3773,16807],392)),
  ([1],(7,[1,-12,69,0,-3381,28812,-117649],32928),(19,[1,-28,413,0,-149093,3648988,-47045881],5926176))]
def strip (a : Int) (c : List Int) : List Int :=
  let v := c.foldl (fun (l : List Int) x => (x + a * l.headD 0) :: l) []
  if v.head? == some 0 then v.tail.reverse else []
def hit (ks : List Int) (w : Witness) : Bool :=
  let (p,c,z) := w
  let q := ks.foldl (fun l d =>
    let sq := (List.range p).any fun t => (t*t : Nat) % p == (d % (p : Int)).toNat
    strip (if sq then (p : Int) else -(p : Int)) l) c
  [5,7,11,13,17,19,23].contains p && q.length + ks.length == c.length &&
  q.head? == some 1 && z != 0 && q.foldl (fun a b => a*(p : Int)+b) 0 == z
theorem noFixed :
  frob.length = 22 ∧ (frob.all fun (l,u,v) => u.1 != v.1 && hit l u && hit l v) = true :=
  by decide +kernel

-- Fields as character subgroups, with the three quadratic generators
-- numbered 1, 2 and 4. In a block, sign ratios span the node field.
def nodeField (t m : Nat) :=
  if m == 146 || m == 56 || (m == 84 && t == 254) then [0,1]
  else if m == 273 || m == 84 then [0,1,2,3] else [0,2]
def fieldsOK (t : Nat) : Bool :=
  let a := (triples.map inc).filter (fun m => sub m t)
  let c := curves t ++ nodes t
  let k := if t == 381 then [0,1,2] else if t == 254 then [0,1,4] else [0,1,2,4]
  (k.all fun i => c.contains i) &&
  (c.all fun i => i < 8 && (t != 381 || i < 4) && (t != 254 || !i.testBit 1)) &&
  (a.zip (blocks t)).all fun (m,b) =>
    let f := nodeField t m
    let l := nodeChars b
    l.length == 2^((sel t).length-4) &&
    (f.all fun j => l.count j * f.length == l.length)
theorem splittingFields : family.all fieldsOK = true := by decide +kernel
end PicardBrauerCert.Brauer
