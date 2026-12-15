
/-! Exact finite certificates for the nine-square surface. See the accompanying
manuscript for the mathematical interpretation and scope of the checks. -/
namespace PicardBrauerCert.Picard
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- Cells in lexicographic grid order, with coordinates m,S,D = E,x,-y.
abbrev Vec := Int × Int × Int
def grid : List Vec :=
  ([-1,0,1] : List Int).flatMap fun i => [-1,0,1].map fun j => (1,i,j)
def select (r : Nat) := (List.range 9).filter (fun i => r.testBit i)
def forms (r : Nat) := (select r).map fun i => grid[i]!
def dot (u v : Vec) : Int := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2
def cross (u v : Vec) : Vec :=
  (u.2.1*v.2.2-u.2.2*v.2.1, u.2.2*v.1-u.1*v.2.2, u.1*v.2.1-u.2.1*v.1)
def mask (l : List Nat) := (l.eraseDups.map (2^·)).sum
def releaseCells (l : List Nat) := 511 - mask l
def six := [[0,1,3],[0,1,7],[1,3,5],[0,1,2],[0,1,4],[0,1,5],[0,1,6],[0,1,8],
            [0,2,6],[1,3,4],[1,4,7],[0,2,4],[0,2,7],[0,4,5],[0,5,7],[0,4,8]].map releaseCells
def eight := [releaseCells [7],releaseCells [8],releaseCells [4]]
def rep (i : Nat) := (six ++ eight)[i]!

-- Fields with basis 1,t,t². k=2 uses t²=a and k=3 uses t³=a+b*t.
structure FieldData where
  p : Nat
  k : Nat
  a : Nat
  b : Nat
deriving Repr, DecidableEq
namespace FieldData
def q (f : FieldData) := f.p ^ f.k
def valid (f : FieldData) : Bool :=
  let p := f.p
  p ≥ 5 && (List.range p).all (fun i => i < 2 || p%i != 0) &&
  (f.k == 1 || ((f.k == 2 || f.k == 3) &&
    (List.range p).all (fun i => i^f.k%p != (f.a + (if f.k == 3 then f.b*i else 0))%p)))
def vec (f : FieldData) (n : Nat) : Vec :=
  (n%f.p, n/f.p%f.p, n/f.p/f.p)
def idx (f : FieldData) (v : Vec) : Nat :=
  let p : Int := f.p
  ((v.1%p) + p*((v.2.1%p) + p*(v.2.2%p))).toNat
def norm (f : FieldData) (v : Vec) : Int :=
  let (x,y,z) := v
  let a : Int := f.a
  let b : Int := f.b
  if f.k == 1 then x else if f.k == 2 then x*x-a*y*y else
  dot v (cross (a*z,x+b*z,y) (a*y,a*z+b*y,x+b*z))
def sq (f : FieldData) (v : Vec) : Vec :=
  let (x,y,z) := v
  let a : Int := f.a
  let b : Int := f.b
  if f.k == 1 then (x*x,0,0) else if f.k == 2 then (x*x+a*y*y,2*x*y,0)
  else (x*x+2*a*y*z,2*x*y+2*b*y*z+a*z*z,y*y+2*x*z+b*z*z)
def chi (f : FieldData) (v : Vec) : Int :=
  let n := (f.norm v % (f.p : Int)).toNat
  if n == 0 then 0 else if n^((f.p-1)/2)%f.p == 1 then 1 else -1
end FieldData

def lin (a b : Int) (s : Vec) : Vec := (a+b*s.1,b*s.2.1,b*s.2.2)
def neg (s : Vec) := lin 0 (-1) s

-- One bit per argument of the quadratic character. Cyclic shifts within
-- each base-p digit implement translations independently, without carries.
def ones (q : Nat) := (1 <<< q) - 1
def pack (f : FieldData) : Nat :=
  (List.range f.q).foldl (fun u i =>
    if f.chi (f.vec i) < 0 then u + (1 <<< i) else u) 0
def shift (q p u d i : Nat) : Nat :=
  if i == 0 then u else
  let lo := ones q / ones (p*d) * ones (i*d)
  ((u &&& lo) <<< ((p-i)*d)) ||| ((u ^^^ (u &&& lo)) >>> (i*d))
def trans (f : FieldData) (u i : Nat) : Nat :=
  let p := f.p
  let v := shift f.q p u 1 (i%p)
  let w := shift f.q p v p (i/p%p)
  shift f.q p w (p*p) (i/p/p)
def bits (q u : Nat) : Nat :=
  let allBits := ones ((q+15)/16*16)
  ([1,2,4,8] : List Nat).foldl (fun v i =>
    let m := allBits / ((1 <<< i) + 1)
    (v &&& m) + ((v >>> i) &&& m)) u % 65535
def row (f : FieldData) (u : Nat) (cs : List Vec) : Int :=
  let z := cs.foldl (fun v c => v ||| (1 <<< f.idx (neg c))) 0
  let n := cs.foldl (fun v c => v ^^^ trans f u (f.idx c)) 0
  (f.q : Int) - bits f.q z - 2 * bits f.q (n ^^^ (n &&& z))

def sixRow (f : FieldData) (u : Nat) (ls : List Vec) (m : Int) (s : Vec) : Int :=
  let a := (ls.map fun (_,i,j) => if j == 0 then f.chi (lin m i s) else f.chi (j,0,0)).prod
  let cs := ls.filterMap (fun (_,i,j) => if j == 0 then none else some (lin (j*m) (i*j) s))
  a * row f u cs
def sixSum (f : FieldData) (u : Nat) (r : Nat) : Int :=
  let ls := forms r
  let top := (ls.map fun v => f.chi (v.2.2,0,0)).prod
  (List.range f.q).foldl (fun v i => v + sixRow f u ls 1 (f.vec i))
    (top + sixRow f u ls 0 (1,0,0))

-- Octic reflection blocks. Put v=z² and sum over v in the ground field.
def octRow (f : FieldData) (u i : Nat) (minus : Bool) (s : Vec) : Int :=
  let a : Int := if i == 17 then 2 else 1
  let h := f.chi (lin 1 (-1) s) * (if i == 18 then f.chi (lin 1 1 s) else 1)
  let cs := [(-1,0,0), neg (f.sq (lin a 1 s)), neg (f.sq (lin a (-1) s))]
  h * f.chi (-1,0,0) * row f u (if minus then (0,0,0)::cs else cs)
def octSum (f : FieldData) (u i : Nat) (minus : Bool) : Int :=
  (List.range f.q).foldl (fun v j => v + octRow f u i minus (f.vec j))
    (if i != 18 then 0 else if minus then (f.q : Int)-2 else -1)
def traceAt (f : FieldData) (i : Nat) : Int :=
  if i < 16 then sixSum f (pack f) (rep i) else octSum f (pack f) ((i-16)/2+16) (i%2 == 1)

def fields : List FieldData := [⟨5,1,1,0⟩,⟨5,2,2,0⟩,⟨5,3,2,1⟩,⟨7,1,1,0⟩,⟨7,2,3,0⟩,⟨7,3,2,0⟩,⟨11,1,1,0⟩,⟨11,2,2,0⟩,⟨11,3,3,1⟩,⟨13,1,1,0⟩,⟨13,2,2,0⟩,⟨13,3,2,0⟩,⟨17,1,1,0⟩,⟨17,2,3,0⟩,⟨17,3,2,1⟩,⟨19,1,1,0⟩,⟨19,2,2,0⟩,⟨19,3,2,0⟩,⟨23,1,1,0⟩,⟨23,2,5,0⟩,⟨23,3,4,1⟩]
def field (j : Nat) : FieldData := fields[j]?.getD ⟨0,0,0,0⟩
theorem fieldCheck : fields.all FieldData.valid = true := by decide +kernel

-- Compute the packed character on an interval, in local indices.
def segment (f : FieldData) (start len : Nat) : Nat :=
  (List.range len).foldl (fun u i =>
    if f.chi (f.vec (start+i)) < 0 then u + (1 <<< i) else u) 0

def subtotal (f : FieldData) (u i start len : Nat) : Int :=
  (List.range len).foldl (fun v j =>
    v + octRow f u ((i-16)/2+16) (i%2 == 1) (f.vec (start+j))) 0

def traces : List (List (List Int)) := [
  [[-5,75],[1,11],[5,75],[4,36],[0,-60],[2,4],[-2,4,142],[2,4],[2,4],[-2,4],[4,36],[-3,29],[3,29],[3,29,267],[3,29],[10,150],[-2,4,142],[1,-3,25],[0,-60],[0,54],[-3,29],[2,54]],
  [[-7,147],[-9,-45],[7,147],[0,196],[2,4,-286],[6,36],[-2,4,286],[4,100],[4,100],[-6,36],[0,196],[11,149],[1,85],[3,-75],[11,149],[2,102],[2,4,-286],[3,-107,723],[-2,4,286],[-4,-26],[-11,149],[12,6]],
  [[25],[-7],[25],[0],[-2,4],[4],[-12,-252],[14],[14],[4],[0],[3],[15],[9,125],[21],[22],[12,-252],[-9,-3],[2,4],[2,-266,-2254],[-3],[8]],
  [[-13,507],[9,315],[13,507],[36,100],[-10,100],[16,100],[-12,-220],[4,484],[4,484],[-16,100],[36,100],[17,653],[23,269],[3,269],[13,845],[30,822],[-12,-220],[7,77,1183],[-10,100],[0,118],[17,653],[-18,630]],
  [[19],[-13],[19],[4],[-14,196],[2],[-14,196],[34],[34],[2],[4],[17],[-15],[33,613],[51],[34],[-14,196],[3,-539],[-14,196],[-14,-506,-2894],[17],[34]],
  [[-15],[-15],[-15],[0],[-12,68],[30],[14,196],[36],[36],[30],[0],[55],[11],[1,685],[19],[26],[-14,196],[5,301],[12,68],[-14,278,3970],[-55],[28]],
  [[-23],[7],[23],[0],[0,-828],[64],[16,900],[14],[14],[-64],[0],[-9],[5],[-9,725],[69],[46],[-16,900],[25,405],[0,-828],[0,230],[9],[32]]]

def raw (i j k : Nat) : Int := (traces[j]![i]![k-1]?).getD 0
set_option Elab.async false
def u8 : Nat := 0x5ade9fba7ce364d0e6863ef9c38680eb11867ad4205613480f01fe834def5d99e9f551e9d99f6d6991bec60a82959e766f57c3bd59062ad9fe18e9c0ced611b628afcdd34bd6633ed6be608d82149339942d344c0acb967714977c68a78864ab9f6142bc050b9186567eaf9c827669490464687d506846475f4d2e827f0fe53795fbd4a19e772a845e3461839e98f45938c3a20684a47f5cec0d33fd76bed052280649fd185c4
theorem bits8_0 : segment (field 8) 0 512 = (u8 >>> 0) &&& ones 512 := by decide +kernel
theorem bits8_1 : segment (field 8) 512 512 = (u8 >>> 512) &&& ones 512 := by decide +kernel
theorem bits8_2 : segment (field 8) 1024 307 = (u8 >>> 1024) &&& ones 307 := by decide +kernel
def parts8 : List Int := [-631,-308,362,-978,-698,566,-662,320,-225]
theorem part8_0 : subtotal (field 8) u8 19 0 160 = parts8[0]! := by decide +kernel
theorem part8_1 : subtotal (field 8) u8 19 160 160 = parts8[1]! := by decide +kernel
theorem part8_2 : subtotal (field 8) u8 19 320 160 = parts8[2]! := by decide +kernel
theorem part8_3 : subtotal (field 8) u8 19 480 160 = parts8[3]! := by decide +kernel
theorem part8_4 : subtotal (field 8) u8 19 640 160 = parts8[4]! := by decide +kernel
theorem part8_5 : subtotal (field 8) u8 19 800 160 = parts8[5]! := by decide +kernel
theorem part8_6 : subtotal (field 8) u8 19 960 160 = parts8[6]! := by decide +kernel
theorem part8_7 : subtotal (field 8) u8 19 1120 160 = parts8[7]! := by decide +kernel
theorem part8_8 : subtotal (field 8) u8 19 1280 51 = parts8[8]! := by decide +kernel
theorem total8 : parts8.sum = raw 19 2 3 := by decide +kernel
def u14 : Nat := 0x44a20eca4f6cb0cf723bf0f1345293b3181d942222babf2f62ccd13b8288be207f9097c0a0dc13030303341b83fb971eb3176cb54f9496f1d5d370204bea13531262a5d5e8f0b84516ecd54275ee78fd5b19d99e56b42bd76c03d0d9e56d94f80fa77af1b29329063046f4da70ce3cd40dc8f821e2c14601e122ae73501388d1fae34a47b169b98de5367f904cb759588e8fdc6f91195a24c2fed9b4948deb64529a1837cd2be6942b5af0cf7f812b215b7f4d53d8817d369e58de23279c7ab72ffaa21c4ef76fd0f47a71c32c6fc11a09b3494a2f36ade61c8c333df56d8b388c8671faaa55f7956bcc1294d917e2601aedb4af86bb63bf9408f9bb4c6178b50be27f6e0a234c1a3f55db605580f178ce05d78e550065d55195869e9ee0a0f064507697969a98aaba400ab71eb20735e8f01aa06dba2fc5c32c45076fe4750ad5e8613078f1029fdc6dd63f52cb7588647a89b294833d6a9efae555d8e61311cd1b6efbccc31296ecd6cf05292cd9158837634c38e7e2f0bf6e7723c455df4ed5e39e4c47b1a796cbe811c33defed884d581fe730f5ad42967d4b3ec185d4a24d7b1292d9b7f43247a9889f633f175e55aed3309fe6ca7b19d968de252c75f8b11c80ace75440780628367840f13b82b38730e8d4c620ce094894daf5ee5f01729b6a79b0bc136eb542d6a79bb98cabf1e77ae42ab37692d978f17aba54648cac857d2000ecbab8f6929f2ad76e8cd78e9dfc1d828c0c2c0c83b05510e89fe047d0141dc8b3746f4fd5c4444a9b818cdc94a2c8f07dc4ef30f36f25370452201f48309821e07b72eb0053df5fd369debd11489444ebdcb65fd7de7006aa76f83c20c8605ce8
theorem bits14_0 : segment (field 14) 0 512 = (u14 >>> 0) &&& ones 512 := by decide +kernel
theorem bits14_1 : segment (field 14) 512 512 = (u14 >>> 512) &&& ones 512 := by decide +kernel
theorem bits14_2 : segment (field 14) 1024 512 = (u14 >>> 1024) &&& ones 512 := by decide +kernel
theorem bits14_3 : segment (field 14) 1536 512 = (u14 >>> 1536) &&& ones 512 := by decide +kernel
theorem bits14_4 : segment (field 14) 2048 512 = (u14 >>> 2048) &&& ones 512 := by decide +kernel
theorem bits14_5 : segment (field 14) 2560 512 = (u14 >>> 2560) &&& ones 512 := by decide +kernel
theorem bits14_6 : segment (field 14) 3072 512 = (u14 >>> 3072) &&& ones 512 := by decide +kernel
theorem bits14_7 : segment (field 14) 3584 512 = (u14 >>> 3584) &&& ones 512 := by decide +kernel
theorem bits14_8 : segment (field 14) 4096 512 = (u14 >>> 4096) &&& ones 512 := by decide +kernel
theorem bits14_9 : segment (field 14) 4608 305 = (u14 >>> 4608) &&& ones 305 := by decide +kernel
def parts14 : List Int := [1433,-1160,-874,1642,536,-882,-826,-352,582,-520,-2066,-608,108,-592,342,1348,-460,228,-320,-1978,652,86,120,410,8,-40,-6,-718,1264,-236,-15]
theorem part14_0 : subtotal (field 14) u14 19 0 160 = parts14[0]! := by decide +kernel
theorem part14_1 : subtotal (field 14) u14 19 160 160 = parts14[1]! := by decide +kernel
theorem part14_2 : subtotal (field 14) u14 19 320 160 = parts14[2]! := by decide +kernel
theorem part14_3 : subtotal (field 14) u14 19 480 160 = parts14[3]! := by decide +kernel
theorem part14_4 : subtotal (field 14) u14 19 640 160 = parts14[4]! := by decide +kernel
theorem part14_5 : subtotal (field 14) u14 19 800 160 = parts14[5]! := by decide +kernel
theorem part14_6 : subtotal (field 14) u14 19 960 160 = parts14[6]! := by decide +kernel
theorem part14_7 : subtotal (field 14) u14 19 1120 160 = parts14[7]! := by decide +kernel
theorem part14_8 : subtotal (field 14) u14 19 1280 160 = parts14[8]! := by decide +kernel
theorem part14_9 : subtotal (field 14) u14 19 1440 160 = parts14[9]! := by decide +kernel
theorem part14_10 : subtotal (field 14) u14 19 1600 160 = parts14[10]! := by decide +kernel
theorem part14_11 : subtotal (field 14) u14 19 1760 160 = parts14[11]! := by decide +kernel
theorem part14_12 : subtotal (field 14) u14 19 1920 160 = parts14[12]! := by decide +kernel
theorem part14_13 : subtotal (field 14) u14 19 2080 160 = parts14[13]! := by decide +kernel
theorem part14_14 : subtotal (field 14) u14 19 2240 160 = parts14[14]! := by decide +kernel
theorem part14_15 : subtotal (field 14) u14 19 2400 160 = parts14[15]! := by decide +kernel
theorem part14_16 : subtotal (field 14) u14 19 2560 160 = parts14[16]! := by decide +kernel
theorem part14_17 : subtotal (field 14) u14 19 2720 160 = parts14[17]! := by decide +kernel
theorem part14_18 : subtotal (field 14) u14 19 2880 160 = parts14[18]! := by decide +kernel
theorem part14_19 : subtotal (field 14) u14 19 3040 160 = parts14[19]! := by decide +kernel
theorem part14_20 : subtotal (field 14) u14 19 3200 160 = parts14[20]! := by decide +kernel
theorem part14_21 : subtotal (field 14) u14 19 3360 160 = parts14[21]! := by decide +kernel
theorem part14_22 : subtotal (field 14) u14 19 3520 160 = parts14[22]! := by decide +kernel
theorem part14_23 : subtotal (field 14) u14 19 3680 160 = parts14[23]! := by decide +kernel
theorem part14_24 : subtotal (field 14) u14 19 3840 160 = parts14[24]! := by decide +kernel
theorem part14_25 : subtotal (field 14) u14 19 4000 160 = parts14[25]! := by decide +kernel
theorem part14_26 : subtotal (field 14) u14 19 4160 160 = parts14[26]! := by decide +kernel
theorem part14_27 : subtotal (field 14) u14 19 4320 160 = parts14[27]! := by decide +kernel
theorem part14_28 : subtotal (field 14) u14 19 4480 160 = parts14[28]! := by decide +kernel
theorem part14_29 : subtotal (field 14) u14 19 4640 160 = parts14[29]! := by decide +kernel
theorem part14_30 : subtotal (field 14) u14 19 4800 113 = parts14[30]! := by decide +kernel
theorem total14 : parts14.sum = raw 19 4 3 := by decide +kernel
def u17 : Nat := 0x445fbf84aa959e5e006573d348858b6d1d7dad1602cdc08f4ea7643ff12f0d246fa352e60fbbe9bd9afda92dd46b2b54a8b833c0c513b85154b689c5be49d56bd651708c5af6139de6b47560265c204d2c9904cc622fd92f1ccb9ec270cf03265c26d1386311565175656aef35a513b8134b2df24fb25e2316a545c0eac0145529904faad78e65cfcd63324e68b07db2378320cf5f05d2bbf89a9c5af2eccf9df34f1c27ef8f09c717e3f2419888a304dc68df216ca610d575d773992e779f8672d37e295414acafca8f8dd262d902379088dd76fb342eb2f1756bc59bb60971663ddf34d160f4e38af5f0628c162d79fcd63c709ed91bfc7e474aeedc68dd99f4c939ef8f10641a0cc4789a97c85ab6d1c91befc2552c05907ddde00653a9dafda8910b09786c45fb5f6b4352e52b3cee047d37b35cf4e43ff4b7514a416441f1a18a4f0b6ab78077e22a40a9d24ac5a9d3ff0c00f6a05dc97f2f909a25eedc13b6c32b51a8d3a8963a5774e38b324e716bcc1988b646eef9a5b8d1bd7c1ef8f1f9ac7c4d4fc7e4a2c1eeccfa28c141906e384ef90b4de381f67d7ceba0cc8c7cba581c1d4dc1ca6030e08fc14274e25a60889d926e67dc29718db32e38d115a297b054ea752b3c9237d48859a6f64b016445fb90ffcf00306a5cadb47afda9b811fe12a92f0dae7a707ddd7dad4b751003dad0c5321341df88c32b58b5392905a05dc9e16d2f76ea40ac6a349ff86441f25fcbd5bc08276c7492ba8966a6e0dccfa7d9f70e08e36cc06646e9c488ad1581c1276486f1c394c0614b87cebbf050ae38d0f974d30452f6096f92265c295170b28b93209944eef6139f64bdb44e0eac0acad5d56bc134b19e06118b4631145154f79ad1ccb8e9c49f3aeee67db038371c6b0e089bc70d30440cc8f0a5c6a6e022b45f0508fb3e93b241f2e98db3394c04bd8214aa0df66b55d77ca8fc5d5a973bc5b205b04b2d37e2375e530829595175977739a3749bc59b3f0cf1bc862cc78b640bb9ccdf668b4dfbc59bf951f298423790a5cef1759629542d825c6e93d575c2375cfc33e2ead52b2b1663ea40ae4268220f98b53a09db4f0b6003db1a8d0efc44bf974a4167492a5eedb43149ff878656aade0205dcea2582b20bdbb8fb771084b9c4480212e0ac827d95e109722def8ac827d95f16f7fdbb8c5bdfe2241c4481f657cf50c
theorem bits17_0 : segment (field 17) 0 512 = (u17 >>> 0) &&& ones 512 := by decide +kernel
theorem bits17_1 : segment (field 17) 512 512 = (u17 >>> 512) &&& ones 512 := by decide +kernel
theorem bits17_2 : segment (field 17) 1024 512 = (u17 >>> 1024) &&& ones 512 := by decide +kernel
theorem bits17_3 : segment (field 17) 1536 512 = (u17 >>> 1536) &&& ones 512 := by decide +kernel
theorem bits17_4 : segment (field 17) 2048 512 = (u17 >>> 2048) &&& ones 512 := by decide +kernel
theorem bits17_5 : segment (field 17) 2560 512 = (u17 >>> 2560) &&& ones 512 := by decide +kernel
theorem bits17_6 : segment (field 17) 3072 512 = (u17 >>> 3072) &&& ones 512 := by decide +kernel
theorem bits17_7 : segment (field 17) 3584 512 = (u17 >>> 3584) &&& ones 512 := by decide +kernel
theorem bits17_8 : segment (field 17) 4096 512 = (u17 >>> 4096) &&& ones 512 := by decide +kernel
theorem bits17_9 : segment (field 17) 4608 512 = (u17 >>> 4608) &&& ones 512 := by decide +kernel
theorem bits17_10 : segment (field 17) 5120 512 = (u17 >>> 5120) &&& ones 512 := by decide +kernel
theorem bits17_11 : segment (field 17) 5632 512 = (u17 >>> 5632) &&& ones 512 := by decide +kernel
theorem bits17_12 : segment (field 17) 6144 512 = (u17 >>> 6144) &&& ones 512 := by decide +kernel
theorem bits17_13 : segment (field 17) 6656 203 = (u17 >>> 6656) &&& ones 203 := by decide +kernel
def parts17 : List Int := [2817,-790,334,-444,-304,486,576,1626,-170,-112,1064,-902,922,1636,-1304,1344,-940,-378,-796,682,240,102,-262,42,436,-1006,-986,1234,-2242,1948,-1008,-116,412,160,330,-294,838,-740,-854,932,696,-366,-873]
theorem part17_0 : subtotal (field 17) u17 19 0 160 = parts17[0]! := by decide +kernel
theorem part17_1 : subtotal (field 17) u17 19 160 160 = parts17[1]! := by decide +kernel
theorem part17_2 : subtotal (field 17) u17 19 320 160 = parts17[2]! := by decide +kernel
theorem part17_3 : subtotal (field 17) u17 19 480 160 = parts17[3]! := by decide +kernel
theorem part17_4 : subtotal (field 17) u17 19 640 160 = parts17[4]! := by decide +kernel
theorem part17_5 : subtotal (field 17) u17 19 800 160 = parts17[5]! := by decide +kernel
theorem part17_6 : subtotal (field 17) u17 19 960 160 = parts17[6]! := by decide +kernel
theorem part17_7 : subtotal (field 17) u17 19 1120 160 = parts17[7]! := by decide +kernel
theorem part17_8 : subtotal (field 17) u17 19 1280 160 = parts17[8]! := by decide +kernel
theorem part17_9 : subtotal (field 17) u17 19 1440 160 = parts17[9]! := by decide +kernel
theorem part17_10 : subtotal (field 17) u17 19 1600 160 = parts17[10]! := by decide +kernel
theorem part17_11 : subtotal (field 17) u17 19 1760 160 = parts17[11]! := by decide +kernel
theorem part17_12 : subtotal (field 17) u17 19 1920 160 = parts17[12]! := by decide +kernel
theorem part17_13 : subtotal (field 17) u17 19 2080 160 = parts17[13]! := by decide +kernel
theorem part17_14 : subtotal (field 17) u17 19 2240 160 = parts17[14]! := by decide +kernel
theorem part17_15 : subtotal (field 17) u17 19 2400 160 = parts17[15]! := by decide +kernel
theorem part17_16 : subtotal (field 17) u17 19 2560 160 = parts17[16]! := by decide +kernel
theorem part17_17 : subtotal (field 17) u17 19 2720 160 = parts17[17]! := by decide +kernel
theorem part17_18 : subtotal (field 17) u17 19 2880 160 = parts17[18]! := by decide +kernel
theorem part17_19 : subtotal (field 17) u17 19 3040 160 = parts17[19]! := by decide +kernel
theorem part17_20 : subtotal (field 17) u17 19 3200 160 = parts17[20]! := by decide +kernel
theorem part17_21 : subtotal (field 17) u17 19 3360 160 = parts17[21]! := by decide +kernel
theorem part17_22 : subtotal (field 17) u17 19 3520 160 = parts17[22]! := by decide +kernel
theorem part17_23 : subtotal (field 17) u17 19 3680 160 = parts17[23]! := by decide +kernel
theorem part17_24 : subtotal (field 17) u17 19 3840 160 = parts17[24]! := by decide +kernel
theorem part17_25 : subtotal (field 17) u17 19 4000 160 = parts17[25]! := by decide +kernel
theorem part17_26 : subtotal (field 17) u17 19 4160 160 = parts17[26]! := by decide +kernel
theorem part17_27 : subtotal (field 17) u17 19 4320 160 = parts17[27]! := by decide +kernel
theorem part17_28 : subtotal (field 17) u17 19 4480 160 = parts17[28]! := by decide +kernel
theorem part17_29 : subtotal (field 17) u17 19 4640 160 = parts17[29]! := by decide +kernel
theorem part17_30 : subtotal (field 17) u17 19 4800 160 = parts17[30]! := by decide +kernel
theorem part17_31 : subtotal (field 17) u17 19 4960 160 = parts17[31]! := by decide +kernel
theorem part17_32 : subtotal (field 17) u17 19 5120 160 = parts17[32]! := by decide +kernel
theorem part17_33 : subtotal (field 17) u17 19 5280 160 = parts17[33]! := by decide +kernel
theorem part17_34 : subtotal (field 17) u17 19 5440 160 = parts17[34]! := by decide +kernel
theorem part17_35 : subtotal (field 17) u17 19 5600 160 = parts17[35]! := by decide +kernel
theorem part17_36 : subtotal (field 17) u17 19 5760 160 = parts17[36]! := by decide +kernel
theorem part17_37 : subtotal (field 17) u17 19 5920 160 = parts17[37]! := by decide +kernel
theorem part17_38 : subtotal (field 17) u17 19 6080 160 = parts17[38]! := by decide +kernel
theorem part17_39 : subtotal (field 17) u17 19 6240 160 = parts17[39]! := by decide +kernel
theorem part17_40 : subtotal (field 17) u17 19 6400 160 = parts17[40]! := by decide +kernel
theorem part17_41 : subtotal (field 17) u17 19 6560 160 = parts17[41]! := by decide +kernel
theorem part17_42 : subtotal (field 17) u17 19 6720 139 = parts17[42]! := by decide +kernel
theorem total17 : parts17.sum = raw 19 5 3 := by decide +kernel
-- Raw power traces.
theorem tr0_0 : traceAt (field 0) 0 = raw 0 0 1 := by decide +kernel
theorem tr0_1 : traceAt (field 0) 1 = raw 1 0 1 := by decide +kernel
theorem tr0_2 : traceAt (field 0) 2 = raw 2 0 1 := by decide +kernel
theorem tr0_3 : traceAt (field 0) 3 = raw 3 0 1 := by decide +kernel
theorem tr0_4 : traceAt (field 0) 4 = raw 4 0 1 := by decide +kernel
theorem tr0_5 : traceAt (field 0) 5 = raw 5 0 1 := by decide +kernel
theorem tr0_6 : traceAt (field 0) 6 = raw 6 0 1 := by decide +kernel
theorem tr0_7 : traceAt (field 0) 7 = raw 7 0 1 := by decide +kernel
theorem tr0_8 : traceAt (field 0) 8 = raw 8 0 1 := by decide +kernel
theorem tr0_9 : traceAt (field 0) 9 = raw 9 0 1 := by decide +kernel
theorem tr0_10 : traceAt (field 0) 10 = raw 10 0 1 := by decide +kernel
theorem tr0_11 : traceAt (field 0) 11 = raw 11 0 1 := by decide +kernel
theorem tr0_12 : traceAt (field 0) 12 = raw 12 0 1 := by decide +kernel
theorem tr0_13 : traceAt (field 0) 13 = raw 13 0 1 := by decide +kernel
theorem tr0_14 : traceAt (field 0) 14 = raw 14 0 1 := by decide +kernel
theorem tr0_15 : traceAt (field 0) 15 = raw 15 0 1 := by decide +kernel
theorem tr0_16 : traceAt (field 0) 16 = raw 16 0 1 := by decide +kernel
theorem tr0_17 : traceAt (field 0) 17 = raw 17 0 1 := by decide +kernel
theorem tr0_18 : traceAt (field 0) 18 = raw 18 0 1 := by decide +kernel
theorem tr0_19 : traceAt (field 0) 19 = raw 19 0 1 := by decide +kernel
theorem tr0_20 : traceAt (field 0) 20 = raw 20 0 1 := by decide +kernel
theorem tr0_21 : traceAt (field 0) 21 = raw 21 0 1 := by decide +kernel
theorem tr1_0 : traceAt (field 1) 0 = raw 0 0 2 := by decide +kernel
theorem tr1_1 : traceAt (field 1) 1 = raw 1 0 2 := by decide +kernel
theorem tr1_2 : traceAt (field 1) 2 = raw 2 0 2 := by decide +kernel
theorem tr1_3 : traceAt (field 1) 3 = raw 3 0 2 := by decide +kernel
theorem tr1_4 : traceAt (field 1) 4 = raw 4 0 2 := by decide +kernel
theorem tr1_5 : traceAt (field 1) 5 = raw 5 0 2 := by decide +kernel
theorem tr1_6 : traceAt (field 1) 6 = raw 6 0 2 := by decide +kernel
theorem tr1_7 : traceAt (field 1) 7 = raw 7 0 2 := by decide +kernel
theorem tr1_8 : traceAt (field 1) 8 = raw 8 0 2 := by decide +kernel
theorem tr1_9 : traceAt (field 1) 9 = raw 9 0 2 := by decide +kernel
theorem tr1_10 : traceAt (field 1) 10 = raw 10 0 2 := by decide +kernel
theorem tr1_11 : traceAt (field 1) 11 = raw 11 0 2 := by decide +kernel
theorem tr1_12 : traceAt (field 1) 12 = raw 12 0 2 := by decide +kernel
theorem tr1_13 : traceAt (field 1) 13 = raw 13 0 2 := by decide +kernel
theorem tr1_14 : traceAt (field 1) 14 = raw 14 0 2 := by decide +kernel
theorem tr1_15 : traceAt (field 1) 15 = raw 15 0 2 := by decide +kernel
theorem tr1_16 : traceAt (field 1) 16 = raw 16 0 2 := by decide +kernel
theorem tr1_17 : traceAt (field 1) 17 = raw 17 0 2 := by decide +kernel
theorem tr1_18 : traceAt (field 1) 18 = raw 18 0 2 := by decide +kernel
theorem tr1_19 : traceAt (field 1) 19 = raw 19 0 2 := by decide +kernel
theorem tr1_20 : traceAt (field 1) 20 = raw 20 0 2 := by decide +kernel
theorem tr1_21 : traceAt (field 1) 21 = raw 21 0 2 := by decide +kernel
theorem tr2_6 : traceAt (field 2) 6 = raw 6 0 3 := by decide +kernel
theorem tr2_13 : traceAt (field 2) 13 = raw 13 0 3 := by decide +kernel
theorem tr2_16 : traceAt (field 2) 16 = raw 16 0 3 := by decide +kernel
theorem tr2_17 : traceAt (field 2) 17 = raw 17 0 3 := by decide +kernel
theorem tr3_0 : traceAt (field 3) 0 = raw 0 1 1 := by decide +kernel
theorem tr3_1 : traceAt (field 3) 1 = raw 1 1 1 := by decide +kernel
theorem tr3_2 : traceAt (field 3) 2 = raw 2 1 1 := by decide +kernel
theorem tr3_3 : traceAt (field 3) 3 = raw 3 1 1 := by decide +kernel
theorem tr3_4 : traceAt (field 3) 4 = raw 4 1 1 := by decide +kernel
theorem tr3_5 : traceAt (field 3) 5 = raw 5 1 1 := by decide +kernel
theorem tr3_6 : traceAt (field 3) 6 = raw 6 1 1 := by decide +kernel
theorem tr3_7 : traceAt (field 3) 7 = raw 7 1 1 := by decide +kernel
theorem tr3_8 : traceAt (field 3) 8 = raw 8 1 1 := by decide +kernel
theorem tr3_9 : traceAt (field 3) 9 = raw 9 1 1 := by decide +kernel
theorem tr3_10 : traceAt (field 3) 10 = raw 10 1 1 := by decide +kernel
theorem tr3_11 : traceAt (field 3) 11 = raw 11 1 1 := by decide +kernel
theorem tr3_12 : traceAt (field 3) 12 = raw 12 1 1 := by decide +kernel
theorem tr3_13 : traceAt (field 3) 13 = raw 13 1 1 := by decide +kernel
theorem tr3_14 : traceAt (field 3) 14 = raw 14 1 1 := by decide +kernel
theorem tr3_15 : traceAt (field 3) 15 = raw 15 1 1 := by decide +kernel
theorem tr3_16 : traceAt (field 3) 16 = raw 16 1 1 := by decide +kernel
theorem tr3_17 : traceAt (field 3) 17 = raw 17 1 1 := by decide +kernel
theorem tr3_18 : traceAt (field 3) 18 = raw 18 1 1 := by decide +kernel
theorem tr3_19 : traceAt (field 3) 19 = raw 19 1 1 := by decide +kernel
theorem tr3_20 : traceAt (field 3) 20 = raw 20 1 1 := by decide +kernel
theorem tr3_21 : traceAt (field 3) 21 = raw 21 1 1 := by decide +kernel
theorem tr4_0 : traceAt (field 4) 0 = raw 0 1 2 := by decide +kernel
theorem tr4_1 : traceAt (field 4) 1 = raw 1 1 2 := by decide +kernel
theorem tr4_2 : traceAt (field 4) 2 = raw 2 1 2 := by decide +kernel
theorem tr4_3 : traceAt (field 4) 3 = raw 3 1 2 := by decide +kernel
theorem tr4_4 : traceAt (field 4) 4 = raw 4 1 2 := by decide +kernel
theorem tr4_5 : traceAt (field 4) 5 = raw 5 1 2 := by decide +kernel
theorem tr4_6 : traceAt (field 4) 6 = raw 6 1 2 := by decide +kernel
theorem tr4_7 : traceAt (field 4) 7 = raw 7 1 2 := by decide +kernel
theorem tr4_8 : traceAt (field 4) 8 = raw 8 1 2 := by decide +kernel
theorem tr4_9 : traceAt (field 4) 9 = raw 9 1 2 := by decide +kernel
theorem tr4_10 : traceAt (field 4) 10 = raw 10 1 2 := by decide +kernel
theorem tr4_11 : traceAt (field 4) 11 = raw 11 1 2 := by decide +kernel
theorem tr4_12 : traceAt (field 4) 12 = raw 12 1 2 := by decide +kernel
theorem tr4_13 : traceAt (field 4) 13 = raw 13 1 2 := by decide +kernel
theorem tr4_14 : traceAt (field 4) 14 = raw 14 1 2 := by decide +kernel
theorem tr4_15 : traceAt (field 4) 15 = raw 15 1 2 := by decide +kernel
theorem tr4_16 : traceAt (field 4) 16 = raw 16 1 2 := by decide +kernel
theorem tr4_17 : traceAt (field 4) 17 = raw 17 1 2 := by decide +kernel
theorem tr4_18 : traceAt (field 4) 18 = raw 18 1 2 := by decide +kernel
theorem tr4_19 : traceAt (field 4) 19 = raw 19 1 2 := by decide +kernel
theorem tr4_20 : traceAt (field 4) 20 = raw 20 1 2 := by decide +kernel
theorem tr4_21 : traceAt (field 4) 21 = raw 21 1 2 := by decide +kernel
theorem tr5_4 : traceAt (field 5) 4 = raw 4 1 3 := by decide +kernel
theorem tr5_6 : traceAt (field 5) 6 = raw 6 1 3 := by decide +kernel
theorem tr5_16 : traceAt (field 5) 16 = raw 16 1 3 := by decide +kernel
theorem tr5_17 : traceAt (field 5) 17 = raw 17 1 3 := by decide +kernel
theorem tr5_18 : traceAt (field 5) 18 = raw 18 1 3 := by decide +kernel
theorem tr6_0 : traceAt (field 6) 0 = raw 0 2 1 := by decide +kernel
theorem tr6_1 : traceAt (field 6) 1 = raw 1 2 1 := by decide +kernel
theorem tr6_2 : traceAt (field 6) 2 = raw 2 2 1 := by decide +kernel
theorem tr6_3 : traceAt (field 6) 3 = raw 3 2 1 := by decide +kernel
theorem tr6_4 : traceAt (field 6) 4 = raw 4 2 1 := by decide +kernel
theorem tr6_5 : traceAt (field 6) 5 = raw 5 2 1 := by decide +kernel
theorem tr6_6 : traceAt (field 6) 6 = raw 6 2 1 := by decide +kernel
theorem tr6_7 : traceAt (field 6) 7 = raw 7 2 1 := by decide +kernel
theorem tr6_8 : traceAt (field 6) 8 = raw 8 2 1 := by decide +kernel
theorem tr6_9 : traceAt (field 6) 9 = raw 9 2 1 := by decide +kernel
theorem tr6_10 : traceAt (field 6) 10 = raw 10 2 1 := by decide +kernel
theorem tr6_11 : traceAt (field 6) 11 = raw 11 2 1 := by decide +kernel
theorem tr6_12 : traceAt (field 6) 12 = raw 12 2 1 := by decide +kernel
theorem tr6_13 : traceAt (field 6) 13 = raw 13 2 1 := by decide +kernel
theorem tr6_14 : traceAt (field 6) 14 = raw 14 2 1 := by decide +kernel
theorem tr6_15 : traceAt (field 6) 15 = raw 15 2 1 := by decide +kernel
theorem tr6_16 : traceAt (field 6) 16 = raw 16 2 1 := by decide +kernel
theorem tr6_17 : traceAt (field 6) 17 = raw 17 2 1 := by decide +kernel
theorem tr6_18 : traceAt (field 6) 18 = raw 18 2 1 := by decide +kernel
theorem tr6_19 : traceAt (field 6) 19 = raw 19 2 1 := by decide +kernel
theorem tr6_20 : traceAt (field 6) 20 = raw 20 2 1 := by decide +kernel
theorem tr6_21 : traceAt (field 6) 21 = raw 21 2 1 := by decide +kernel
theorem tr7_4 : traceAt (field 7) 4 = raw 4 2 2 := by decide +kernel
theorem tr7_6 : traceAt (field 7) 6 = raw 6 2 2 := by decide +kernel
theorem tr7_13 : traceAt (field 7) 13 = raw 13 2 2 := by decide +kernel
theorem tr7_16 : traceAt (field 7) 16 = raw 16 2 2 := by decide +kernel
theorem tr7_17 : traceAt (field 7) 17 = raw 17 2 2 := by decide +kernel
theorem tr7_18 : traceAt (field 7) 18 = raw 18 2 2 := by decide +kernel
theorem tr7_19 : traceAt (field 7) 19 = raw 19 2 2 := by decide +kernel
theorem tr9_0 : traceAt (field 9) 0 = raw 0 3 1 := by decide +kernel
theorem tr9_1 : traceAt (field 9) 1 = raw 1 3 1 := by decide +kernel
theorem tr9_2 : traceAt (field 9) 2 = raw 2 3 1 := by decide +kernel
theorem tr9_3 : traceAt (field 9) 3 = raw 3 3 1 := by decide +kernel
theorem tr9_4 : traceAt (field 9) 4 = raw 4 3 1 := by decide +kernel
theorem tr9_5 : traceAt (field 9) 5 = raw 5 3 1 := by decide +kernel
theorem tr9_6 : traceAt (field 9) 6 = raw 6 3 1 := by decide +kernel
theorem tr9_7 : traceAt (field 9) 7 = raw 7 3 1 := by decide +kernel
theorem tr9_8 : traceAt (field 9) 8 = raw 8 3 1 := by decide +kernel
theorem tr9_9 : traceAt (field 9) 9 = raw 9 3 1 := by decide +kernel
theorem tr9_10 : traceAt (field 9) 10 = raw 10 3 1 := by decide +kernel
theorem tr9_11 : traceAt (field 9) 11 = raw 11 3 1 := by decide +kernel
theorem tr9_12 : traceAt (field 9) 12 = raw 12 3 1 := by decide +kernel
theorem tr9_13 : traceAt (field 9) 13 = raw 13 3 1 := by decide +kernel
theorem tr9_14 : traceAt (field 9) 14 = raw 14 3 1 := by decide +kernel
theorem tr9_15 : traceAt (field 9) 15 = raw 15 3 1 := by decide +kernel
theorem tr9_16 : traceAt (field 9) 16 = raw 16 3 1 := by decide +kernel
theorem tr9_17 : traceAt (field 9) 17 = raw 17 3 1 := by decide +kernel
theorem tr9_18 : traceAt (field 9) 18 = raw 18 3 1 := by decide +kernel
theorem tr9_19 : traceAt (field 9) 19 = raw 19 3 1 := by decide +kernel
theorem tr9_20 : traceAt (field 9) 20 = raw 20 3 1 := by decide +kernel
theorem tr9_21 : traceAt (field 9) 21 = raw 21 3 1 := by decide +kernel
theorem tr10_0 : traceAt (field 10) 0 = raw 0 3 2 := by decide +kernel
theorem tr10_1 : traceAt (field 10) 1 = raw 1 3 2 := by decide +kernel
theorem tr10_2 : traceAt (field 10) 2 = raw 2 3 2 := by decide +kernel
theorem tr10_3 : traceAt (field 10) 3 = raw 3 3 2 := by decide +kernel
theorem tr10_4 : traceAt (field 10) 4 = raw 4 3 2 := by decide +kernel
theorem tr10_5 : traceAt (field 10) 5 = raw 5 3 2 := by decide +kernel
theorem tr10_6 : traceAt (field 10) 6 = raw 6 3 2 := by decide +kernel
theorem tr10_7 : traceAt (field 10) 7 = raw 7 3 2 := by decide +kernel
theorem tr10_8 : traceAt (field 10) 8 = raw 8 3 2 := by decide +kernel
theorem tr10_9 : traceAt (field 10) 9 = raw 9 3 2 := by decide +kernel
theorem tr10_10 : traceAt (field 10) 10 = raw 10 3 2 := by decide +kernel
theorem tr10_11 : traceAt (field 10) 11 = raw 11 3 2 := by decide +kernel
theorem tr10_12 : traceAt (field 10) 12 = raw 12 3 2 := by decide +kernel
theorem tr10_13 : traceAt (field 10) 13 = raw 13 3 2 := by decide +kernel
theorem tr10_14 : traceAt (field 10) 14 = raw 14 3 2 := by decide +kernel
theorem tr10_15 : traceAt (field 10) 15 = raw 15 3 2 := by decide +kernel
theorem tr10_16 : traceAt (field 10) 16 = raw 16 3 2 := by decide +kernel
theorem tr10_17 : traceAt (field 10) 17 = raw 17 3 2 := by decide +kernel
theorem tr10_18 : traceAt (field 10) 18 = raw 18 3 2 := by decide +kernel
theorem tr10_19 : traceAt (field 10) 19 = raw 19 3 2 := by decide +kernel
theorem tr10_20 : traceAt (field 10) 20 = raw 20 3 2 := by decide +kernel
theorem tr10_21 : traceAt (field 10) 21 = raw 21 3 2 := by decide +kernel
theorem tr11_17 : traceAt (field 11) 17 = raw 17 3 3 := by decide +kernel
theorem tr12_0 : traceAt (field 12) 0 = raw 0 4 1 := by decide +kernel
theorem tr12_1 : traceAt (field 12) 1 = raw 1 4 1 := by decide +kernel
theorem tr12_2 : traceAt (field 12) 2 = raw 2 4 1 := by decide +kernel
theorem tr12_3 : traceAt (field 12) 3 = raw 3 4 1 := by decide +kernel
theorem tr12_4 : traceAt (field 12) 4 = raw 4 4 1 := by decide +kernel
theorem tr12_5 : traceAt (field 12) 5 = raw 5 4 1 := by decide +kernel
theorem tr12_6 : traceAt (field 12) 6 = raw 6 4 1 := by decide +kernel
theorem tr12_7 : traceAt (field 12) 7 = raw 7 4 1 := by decide +kernel
theorem tr12_8 : traceAt (field 12) 8 = raw 8 4 1 := by decide +kernel
theorem tr12_9 : traceAt (field 12) 9 = raw 9 4 1 := by decide +kernel
theorem tr12_10 : traceAt (field 12) 10 = raw 10 4 1 := by decide +kernel
theorem tr12_11 : traceAt (field 12) 11 = raw 11 4 1 := by decide +kernel
theorem tr12_12 : traceAt (field 12) 12 = raw 12 4 1 := by decide +kernel
theorem tr12_13 : traceAt (field 12) 13 = raw 13 4 1 := by decide +kernel
theorem tr12_14 : traceAt (field 12) 14 = raw 14 4 1 := by decide +kernel
theorem tr12_15 : traceAt (field 12) 15 = raw 15 4 1 := by decide +kernel
theorem tr12_16 : traceAt (field 12) 16 = raw 16 4 1 := by decide +kernel
theorem tr12_17 : traceAt (field 12) 17 = raw 17 4 1 := by decide +kernel
theorem tr12_18 : traceAt (field 12) 18 = raw 18 4 1 := by decide +kernel
theorem tr12_19 : traceAt (field 12) 19 = raw 19 4 1 := by decide +kernel
theorem tr12_20 : traceAt (field 12) 20 = raw 20 4 1 := by decide +kernel
theorem tr12_21 : traceAt (field 12) 21 = raw 21 4 1 := by decide +kernel
theorem tr13_4 : traceAt (field 13) 4 = raw 4 4 2 := by decide +kernel
theorem tr13_6 : traceAt (field 13) 6 = raw 6 4 2 := by decide +kernel
theorem tr13_13 : traceAt (field 13) 13 = raw 13 4 2 := by decide +kernel
theorem tr13_16 : traceAt (field 13) 16 = raw 16 4 2 := by decide +kernel
theorem tr13_17 : traceAt (field 13) 17 = raw 17 4 2 := by decide +kernel
theorem tr13_18 : traceAt (field 13) 18 = raw 18 4 2 := by decide +kernel
theorem tr13_19 : traceAt (field 13) 19 = raw 19 4 2 := by decide +kernel
theorem tr15_0 : traceAt (field 15) 0 = raw 0 5 1 := by decide +kernel
theorem tr15_1 : traceAt (field 15) 1 = raw 1 5 1 := by decide +kernel
theorem tr15_2 : traceAt (field 15) 2 = raw 2 5 1 := by decide +kernel
theorem tr15_3 : traceAt (field 15) 3 = raw 3 5 1 := by decide +kernel
theorem tr15_4 : traceAt (field 15) 4 = raw 4 5 1 := by decide +kernel
theorem tr15_5 : traceAt (field 15) 5 = raw 5 5 1 := by decide +kernel
theorem tr15_6 : traceAt (field 15) 6 = raw 6 5 1 := by decide +kernel
theorem tr15_7 : traceAt (field 15) 7 = raw 7 5 1 := by decide +kernel
theorem tr15_8 : traceAt (field 15) 8 = raw 8 5 1 := by decide +kernel
theorem tr15_9 : traceAt (field 15) 9 = raw 9 5 1 := by decide +kernel
theorem tr15_10 : traceAt (field 15) 10 = raw 10 5 1 := by decide +kernel
theorem tr15_11 : traceAt (field 15) 11 = raw 11 5 1 := by decide +kernel
theorem tr15_12 : traceAt (field 15) 12 = raw 12 5 1 := by decide +kernel
theorem tr15_13 : traceAt (field 15) 13 = raw 13 5 1 := by decide +kernel
theorem tr15_14 : traceAt (field 15) 14 = raw 14 5 1 := by decide +kernel
theorem tr15_15 : traceAt (field 15) 15 = raw 15 5 1 := by decide +kernel
theorem tr15_16 : traceAt (field 15) 16 = raw 16 5 1 := by decide +kernel
theorem tr15_17 : traceAt (field 15) 17 = raw 17 5 1 := by decide +kernel
theorem tr15_18 : traceAt (field 15) 18 = raw 18 5 1 := by decide +kernel
theorem tr15_19 : traceAt (field 15) 19 = raw 19 5 1 := by decide +kernel
theorem tr15_20 : traceAt (field 15) 20 = raw 20 5 1 := by decide +kernel
theorem tr15_21 : traceAt (field 15) 21 = raw 21 5 1 := by decide +kernel
theorem tr16_4 : traceAt (field 16) 4 = raw 4 5 2 := by decide +kernel
theorem tr16_6 : traceAt (field 16) 6 = raw 6 5 2 := by decide +kernel
theorem tr16_13 : traceAt (field 16) 13 = raw 13 5 2 := by decide +kernel
theorem tr16_16 : traceAt (field 16) 16 = raw 16 5 2 := by decide +kernel
theorem tr16_17 : traceAt (field 16) 17 = raw 17 5 2 := by decide +kernel
theorem tr16_18 : traceAt (field 16) 18 = raw 18 5 2 := by decide +kernel
theorem tr16_19 : traceAt (field 16) 19 = raw 19 5 2 := by decide +kernel
theorem tr18_0 : traceAt (field 18) 0 = raw 0 6 1 := by decide +kernel
theorem tr18_1 : traceAt (field 18) 1 = raw 1 6 1 := by decide +kernel
theorem tr18_2 : traceAt (field 18) 2 = raw 2 6 1 := by decide +kernel
theorem tr18_3 : traceAt (field 18) 3 = raw 3 6 1 := by decide +kernel
theorem tr18_4 : traceAt (field 18) 4 = raw 4 6 1 := by decide +kernel
theorem tr18_5 : traceAt (field 18) 5 = raw 5 6 1 := by decide +kernel
theorem tr18_6 : traceAt (field 18) 6 = raw 6 6 1 := by decide +kernel
theorem tr18_7 : traceAt (field 18) 7 = raw 7 6 1 := by decide +kernel
theorem tr18_8 : traceAt (field 18) 8 = raw 8 6 1 := by decide +kernel
theorem tr18_9 : traceAt (field 18) 9 = raw 9 6 1 := by decide +kernel
theorem tr18_10 : traceAt (field 18) 10 = raw 10 6 1 := by decide +kernel
theorem tr18_11 : traceAt (field 18) 11 = raw 11 6 1 := by decide +kernel
theorem tr18_12 : traceAt (field 18) 12 = raw 12 6 1 := by decide +kernel
theorem tr18_13 : traceAt (field 18) 13 = raw 13 6 1 := by decide +kernel
theorem tr18_14 : traceAt (field 18) 14 = raw 14 6 1 := by decide +kernel
theorem tr18_15 : traceAt (field 18) 15 = raw 15 6 1 := by decide +kernel
theorem tr18_16 : traceAt (field 18) 16 = raw 16 6 1 := by decide +kernel
theorem tr18_17 : traceAt (field 18) 17 = raw 17 6 1 := by decide +kernel
theorem tr18_18 : traceAt (field 18) 18 = raw 18 6 1 := by decide +kernel
theorem tr18_19 : traceAt (field 18) 19 = raw 19 6 1 := by decide +kernel
theorem tr18_20 : traceAt (field 18) 20 = raw 20 6 1 := by decide +kernel
theorem tr18_21 : traceAt (field 18) 21 = raw 21 6 1 := by decide +kernel
theorem tr19_4 : traceAt (field 19) 4 = raw 4 6 2 := by decide +kernel
theorem tr19_6 : traceAt (field 19) 6 = raw 6 6 2 := by decide +kernel
theorem tr19_13 : traceAt (field 19) 13 = raw 13 6 2 := by decide +kernel
theorem tr19_16 : traceAt (field 19) 16 = raw 16 6 2 := by decide +kernel
theorem tr19_17 : traceAt (field 19) 17 = raw 17 6 2 := by decide +kernel
theorem tr19_18 : traceAt (field 19) 18 = raw 18 6 2 := by decide +kernel
theorem tr19_19 : traceAt (field 19) 19 = raw 19 6 2 := by decide +kernel


-- Orthogonal reconstruction. Coefficients list det(1 - U F), low to high.
def primes : List Nat := [5,7,11,13,17,19,23]
def dims : List Nat := [3,3,3,4,4,4,4,4,4,4,4,5,5,5,5,6,4,5,4,6,5,6]
def split : List (List Int) := [[-2],[],[1],[1,-1],[],[1],[],[1],[1],[-2],[1,-1],[1,-3],[1,3],[1],[1,1,2],[1,1,-1,3],[],[],[],[],[-1,3],[1]]
def discChars : List Int := [-2,-2,-2,-1,6,3,3,-3,-3,-6,-1,-3,-6,2,-6,-3,3,-6,6,-2,3,-3]
def leg (p : Nat) (a : Int) := FieldData.chi ⟨p,1,1,0⟩ (a,0,0)
def degR (i : Nat) := dims[i]! - split[i]!.length - (if i == 21 then 3 else 0)
def stripped (i j k : Nat) : Int :=
  let p := primes[j]!
  raw i j k - ((split[i]!).map fun a => ((p : Int)*leg p a)^k).sum
def powerSum (i j k : Nat) :=
  stripped i j k - if i == 21 then stripped 20 j k else 0

def newton (i j : Nat) : Int × Int × Int :=
  let a := powerSum i j 1
  let b := powerSum i j 2
  let c := powerSum i j 3
  (a, (a^2-b)/2, (a^3-3*a*b+2*c)/6)

def compatible (i : Nat) (u : Int) : Bool :=
  (i != 19 || u < 0) && (List.range 7).all fun j =>
    let p : Int := primes[j]!
    let s := leg primes[j]! u
    let n := traces[j]![i]!.length
    let (a,b,c) := newton i j
    let d := degR i
    n >= min 2 (d/2) && (n < 2 || 2*b == a^2-powerSum i j 2) &&
    (n < 3 || 6*c == a^3-3*a*powerSum i j 2+2*powerSum i j 3) &&
    match d with
    | 2 => (s == 1 || a == 0) && (n < 2 || b == s*p^2)
    | 3 => n < 2 || b == s*p*a
    | 4 => (b == 0 || s == 1) && (n < 3 || c == s*p^2*a)
    | 5 => n < 3 || c == s*p*b
    | 6 => s == 1 || n < 3 || c == 0
    | _ => false
def choices (i : Nat) := ([-1,1,-2,2,-3,3,-6,6] : List Int).filter (compatible i)
theorem signs : (List.range 22).map choices = discChars.map (fun d => [d]) := by decide +kernel

abbrev Poly := List Int
def plus : Poly → Poly → Poly
  | [], g => g
  | f, [] => f
  | a::f,b::g => (a+b)::plus f g
def mul : Poly → Poly → Poly
  | [], _ => []
  | a::f,g => plus (g.map (a*·)) (if f.isEmpty then [] else 0::mul f g)
def atX (f : Poly) (x : Int) := f.foldr (fun a z => a+x*z) 0
def residual (i j : Nat) : Poly :=
  let p : Int := primes[j]!
  let s := leg primes[j]! discChars[i]!
  let (a,b,c) := newton i j
  match degR i with
  | 2 => [1,-a,s*p^2]
  | 3 => [1,-a,s*p*a,-s*p^3]
  | 4 => [1,-a,b,-s*p^2*a,s*p^4]
  | 5 => [1,-a,b,-s*p*b,s*p^3*a,-s*p^5]
  | _ => [1,-a,b,(if s == 1 then -c else 0),s*p^2*b,-s*p^4*a,s*p^6]
def frobenius (i j : Nat) : Poly :=
  let p := primes[j]!
  let r := if i == 21 then mul (residual i j) (residual 20 j) else residual i j
  split[i]!.foldl (fun g d => mul g [1,-(p : Int)*leg p d]) r

-- Strip the forced eigenvalue s*p in odd degree.
def nonCyc (i j : Nat) : Poly :=
  let p : Int := primes[j]!
  let t := leg primes[j]! discChars[i]! * p
  let (a,b,_) := newton i j
  match degR i with
  | 3 => [1,t-a,p^2]
  | 5 => [1,t-a,b+t*(t-a),p^2*(t-a),p^4]
  | _ => residual i j

-- Test normalized reciprocal polynomials in y=x+1/x for cyclotomic divisors.
def remMonic (g h : Poly) : Poly :=
  (List.range (g.length+1-h.length)).foldl (fun f _ =>
    (plus f (h.map ((-f.head!) * ·))).tail!) g
def realCyclo : List Poly :=
  [[1,2],[1,1],[1,0],[1,-1],[1,-2],[1,1,-1],[1,-1,-1],[1,0,-2],[1,0,-3],
   [1,1,-2,-1],[1,-1,-2,1],[1,0,-3,1],[1,0,-3,-1]]
def yPoly (p : Int) (g : Poly) : Poly :=
  match g.length with
  | 3 => [p,g[1]!]
  | 5 => [p^2,p*g[1]!,g[2]!-2*p^2]
  | _ => [p^3,p^2*g[1]!,p*g[2]!-3*p^3,g[3]!-2*p^2*g[1]!]
def testNC (i j : Nat) : Bool :=
  let g := nonCyc i j
  let p : Int := primes[j]!
  let h := if degR i % 2 == 0 then g else mul g [1,-p*leg primes[j]! discChars[i]!]
  h == residual i j && g.length == 2*(degR i / 2)+1 &&
  (List.range (degR i/2+1)).all (fun k => g[g.length-1-k]! == p^(g.length-1-2*k)*g[k]!) &&
  realCyclo.all fun v => (remMonic (yPoly p g) v).any (· != 0)
def delta (i j : Nat) : Int :=
  let h := (nonCyc i j).reverse
  let p : Int := primes[j]!
  atX h p * atX h (-p)
def single : List (Nat × Nat) := [(4,0),(6,2),(13,1),(16,2),(18,5),(19,2)]
def double : List (Nat × Nat × Nat) :=
  [(1,0,1),(5,0,1),(7,0,2),(8,0,2),(9,0,1),(11,0,2),(12,0,1),(17,1,2),(20,1,2)]
def v3odd (a : Int) := a%3 == 0 && a%9 != 0
def mismatch (a b : Int) := (v3odd a && (b%3 != 0 || (b%9 == 0 && b%27 != 0))) || (v3odd b && (a%3 != 0 || (a%9 == 0 && a%27 != 0)))
theorem onePrime : single.all (fun (i,j) => testNC i j && degR i % 2 == 0) = true := by decide +kernel
theorem twoPrimes : double.all (fun (i,j,k) =>
  testNC i j && testNC i k && degR i % 2 == 1 &&
  mismatch (delta i j) (delta i k)) = true := by decide +kernel



theorem sufficient : (List.range 7).all (fun j =>
  (leg primes[j]! discChars[19]! == -1 || traces[j]![19]!.length == 3) &&
  traces[j]![20]!.length >= traces[j]![21]!.length &&
  (List.range 22).all fun i => (frobenius i j).length == dims[i]! + 1) = true := by decide +kernel

-- Pair intersections and determinant control for good reduction.
def pts : List Vec := [(1,1,0),(1,0,1),(0,1,-1),(1,2,-1),(1,-1,2),(1,1,1),(0,0,1),(1,1,-1),(1,1,2),(1,1,-2),(1,2,1),(0,1,1),(1,0,-1),(1,-1,-2),(0,1,0),(1,-1,1),(1,-2,1),(1,-2,-1),(1,-1,-1),(1,-1,0)]
def incidence (p : Vec) := mask ((List.range 9).filter fun i => dot p grid[i]! == 0)
def triples := (pts.map incidence).filter (fun r => (select r).length == 3)
def pairs := (List.range 9).flatMap fun i => (List.range i).map fun j => (i,j)
theorem arrangement :
    pts.length = 20 ∧
    (pts.all fun u => u != (0,0,0) && (pts.filter fun v => cross u v == (0,0,0)).length == 1) = true ∧
    (pairs.all fun (i,j) =>
      let v := cross grid[i]! grid[j]!
      v != (0,0,0) && pts.any (fun w => cross v w == (0,0,0)) &&
      grid.all (fun l => (dot v l).natAbs ≤ 4)) = true ∧
    ((pts.map incidence).countP fun r => (select r).length == 2) = 12 ∧ triples.length = 8 ∧
    triples.length * 2^(9-3-1) = 256 := by decide +kernel

def orbit (r : Nat) := ((List.range 8).map (fun k => mask ((select r).map fun i =>
  let x := if k.testBit 0 then i%3 else i/3
  let y := if k.testBit 0 then i/3 else i%3
  3*(if k.testBit 1 then 2-x else x)+(if k.testBit 2 then 2-y else y)))).eraseDups
def sets (k : Nat) := (List.range 512).filter fun r => (select r).length == k
def tCount (r : Nat) := triples.countP fun a => a &&& r == a
def nodes (r : Nat) := triples.countP fun a => a &&& r == 0
def baseDim (r : Nat) :=
  let n := (select r).length
  if n == 0 then 1 else (n-2)*(n-3)/2 - tCount r
def pg (r : Nat) := let a := (select r).length / 2; (a-1)*(a-2)/2
def summary (k : Nat) :=
  let l := sets k
  let b := (l.map baseDim).sum
  let z := (l.map nodes).sum
  let g := (l.map pg).sum
  [l.length,(l.map fun r => (orbit r).min?.getD 0).eraseDups.length,z,b,g,b+z-2*g]
theorem hodge : [0,2,4,6,8].map summary =
  [[1,1,8,1,0,9],[36,8,120,0,0,120],[126,23,120,78,0,198],
   [84,16,8,344,84,184],[9,3,0,87,27,33]] := by decide +kernel
theorem orbits :
  ((sets 6).all (six.flatMap orbit).contains) = true ∧ ((sets 8).all (eight.flatMap orbit).contains) = true ∧
  six.map baseDim = dims.take 16 ∧ eight.map baseDim = [9,10,11] ∧
  (six ++ eight).map (fun r => (orbit r).length) =
    [4,8,4,4,8,8,8,8,4,4,2,4,4,8,4,2,4,4,1] := by decide +kernel
def sixT := ((List.range 16).map fun i => (orbit (rep i)).length * degR i).sum
def eightT := 4*(degR 16+degR 17)+4*(degR 18+degR 19)+2*degR 20+degR 21
theorem ledger :
    sixT = 256 ∧ eightT = 84 ∧
    9+120+198+184+33 = 544 ∧ 544+2*(84+27) = 766 ∧
    766-sixT-eightT = 426 ∧ 256+1+78 = 335 ∧
    335+(344-sixT)+1 = 424 ∧ 426 < 518 := by decide +kernel


-- Binary homogeneous polynomials are stored by increasing power of v in [u:v].
def scale (a : Int) (p : Poly) := p.map (a*·)
def sub (p q : Poly) := plus p (scale (-1) q)
def restrictTo (v : List Poly) (l : Vec) : Poly :=
  plus v[0]! (plus (scale l.2.1 v[1]!) (scale l.2.2 v[2]!))
def product (ps : List Poly) := ps.foldl mul [1]
def lineParam (l : Vec) : List Poly :=
  let (a,b,c) := l
  if c != 0 then [[c,0],[0,c],[-a,-b]]
  else if b != 0 then [[b,0],[-a,0],[0,b]] else [[0,0],[1,0],[0,1]]
def splitLines : List (List Vec) := [
  [(3,1,1)],
  [],
  [(0,1,0)],
  [(0,1,0),(2,1,0)],
  [],
  [(0,1,0)],
  [],
  [(0,1,0)],
  [(0,1,1)],
  [(3,1,1)],
  [(0,0,1),(1,0,0)],
  [(0,1,0),(2,1,0)],
  [(0,1,0),(2,1,0)],
  [(0,1,0)],
  [(0,0,1),(0,1,0),(1,-1,-1)],
  [(0,0,1),(0,1,0),(1,0,0)]]
def propLin (p q : Poly) := p[0]!*q[1]! == p[1]!*q[0]!
def checkLine (r : Nat) (l : Vec) (d : Int) : Bool :=
  let ps := (forms r).map (restrictTo (lineParam l))
  let a : Int := (ps.map fun (p : Poly) => if p[0]! == 0 then p[1]! else p[0]!).prod
  let k := (a*d).toNat
  a*d > 0 && Nat.sqrt k ^ 2 == k &&
    ps.all fun p => ps.countP (propLin p) == 2
theorem lineCertificates : (List.range 16).all (fun i =>
    let ls := splitLines[i]!
    ls.length + (if i == 15 then 1 else 0) == split[i]!.length &&
    ls.eraseDups.length == ls.length &&
    (ls.zip split[i]!).all fun (l,d) => checkLine (rep i) l d) = true := by decide +kernel

-- Octic with centre omitted, variables U=S² and V=D².
def centre (m2 : Poly) : Poly :=
  let u := [1,0]
  let v := [0,1]
  let b := sub (sub m2 u) v
  product [sub m2 u,sub m2 v,sub (mul b b) [0,4,0]]
theorem centreEquations :
    centre [0,0] = [0,1,-2,1,0] ∧
    centre [1,1] = [0,0,-4,0,0] ∧
    centre [1,-3] = [0,0,12,-96,192] := by decide +kernel

-- Checks on Ben Singer's Comps.m (commit 558c999). Bit order abcdmefgh.
-- Each mask is the union of parity differences for terms of one record.
def supports : List Nat := [
  31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,47,47,47,47
  ,47,47,47,47,47,47,47,47,47,47,47,47,79,79,79,79,79,79,79,79
  ,79,79,79,79,79,79,79,79,271,271,271,271,271,271,271,271,455,455,455,455
  ,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455
  ,455,455,455,455,455,455,455,455,310,55,91,496,472,217,436,310,55,91,496,472
  ,217,436,310,55,91,496,472,217,436,310,55,91,496,472,217,436,310,55,91,496
  ,472,217,436,310,55,91,496,472,217,436,310,55,91,496,472,217,436,310,55,91
  ,496,472,217,436,310,55,91,496,472,217,436,310,55,91,496,472,217,436,310,55
  ,91,496,472,217,436,310,55,91,496,472,217,436,310,55,91,496,472,217,436,310
  ,55,91,496,472,217,436,310,55,91,496,472,217,436,310,55,91,496,472,217,436
  ,422,203,488,422,203,488,488,203,422,422,203,488,422,203,488,488,203,422,422,203
  ,488,488,203,422,422,203,488,488,203,422,422,203,488,488,203,422,422,203,488,422
  ,203,488,488,203,422,422,203,488,295,295,484,457,457,484,295,484,457,295,295,484
  ,457,457,484,295,295,484,457,457,484,295,484,457,295,295,484,457,457,484,295,295
  ,484,457,457,484,295,484,457,295,295,484,457,457,484,295,484,457,358,103,331,481
  ,460,205,421,358,103,331,481,460,205,421,358,103,331,481,460,205,421,358,103,331
  ,481,460,205,421,358,103,331,481,460,205,421,358,103,331,481,460,205,421,358,103
  ,331,481,460,205,421,358,103,331,481,460,205,421,365,365,365,365,365,365,365,365
  ,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365
  ,365,365,365,365,30,27,27,23,23,15,15,46,43,45,39,39,77,77,75,75
  ,71,71,139,143,143,143,143,143,143,143,143,135,135,269,263,263,197,195,326,323
  ,51,306,353,153,180,240,408,90,216,54,432,432,216,54,89,308,464,464,308,89
  ,201,420,480,456,294,201,420,480,456,294,166,232,424,418,202,390,360,449,293,452
  ,356,329,449,293,452,356,329,233,167,428,482,458,302,107,233,167,428,482,458,302
  ,107,233,167,428,482,458,302,107,233,167,428,482,458,302,107,233,167,428,482,458
  ,302,107,233,167,428,482,458,302,107,233,167,428,482,458,302,107,233,167,428,482
  ,458,302,107,105,300,450,450,300,105,101,389,332]
theorem outsideCentre : supports.length = 532 ∧
    supports.all (fun r => r &&& 495 != 495) = true := by decide +kernel
def orderAS : List Nat := [7,0,5,2,4,6,3,8,1]
def asGrid (m : Nat) := mask ((select m).map fun i => orderAS[i]!)
-- The radicals i, sqrt(2), sqrt(3) have bits 0,1,2.
def rad (r : Nat) : Int := ([1,-1,2,-2,3,-3,6,-6] : List Int)[r]!
abbrev Term := Int × Nat × List Nat
abbrev Datum := Nat × List Poly × List (Nat × Poly) × List (List Term)
def records : List Datum := [
  (417,[[6,12,6],[30,-12,-6],[-24,24,-24]],[(0,[6,0]),(0,[0,6]),(3,[3,-3]),(5,[4,-2]),(6,[1,1]),(0,[0,0]),(0,[0,0]),(0,[0,0]),(0,[0,0])],
    [[(1,0,[0,0]),(1,0,[1,1]),(1,0,[2,2]),(-3,0,[4,4])],
     [(1,0,[3,3]),(-2,0,[4,4]),(1,0,[5,5])],
     [(-3,0,[4,4]),(1,0,[6,6]),(1,0,[7,7]),(1,0,[8,8])],
     [(1,0,[0,0]),(1,0,[3,3]),(-3,0,[4,4]),(1,0,[6,6])],
     [(1,0,[1,1]),(-2,0,[4,4]),(1,0,[7,7])],
     [(1,0,[2,2]),(-3,0,[4,4]),(1,0,[5,5]),(1,0,[8,8])],
     [(1,0,[0,0]),(-2,0,[4,4]),(1,0,[8,8])],
     [(1,0,[2,2]),(-2,0,[4,4]),(1,0,[6,6])],
     [(1,2,[2]),(-1,1,[0]),(1,1,[1])],
     [(1,4,[3]),(-2,1,[0]),(1,1,[1])],
     [(1,6,[4]),(-1,0,[0]),(-1,0,[1])]]),
  (505,[[24,48,24],[24,48,96],[12,96,120]],[(0,[0,0]),(5,[2,8]),(0,[6,12]),(0,[0,0]),(6,[2,2]),(0,[6,0]),(0,[0,0]),(0,[0,0]),(3,[0,6])],
    [[(360,3,[6,6]),(-72,3,[7,7]),(864,0,[5,8]),(-720,3,[8,8])],
     [(27,0,[5,5]),(-36,0,[6,6]),(-9,0,[7,7]),(18,0,[8,8])],
     [(9,0,[4]),(-3,6,[5]),(3,5,[8])],
     [(27,0,[3,3]),(18,0,[6,6]),(-9,0,[7,7]),(-36,0,[8,8])],
     [(1,0,[2]),(-1,0,[5]),(1,3,[8])],
     [(9,0,[1]),(-3,5,[5]),(-6,6,[8])],
     [(27,0,[0,0]),(-18,0,[6,6]),(-18,0,[7,7]),(9,0,[8,8])]]),
  (506,[[36,0,0],[-48,48,-48],[-12,48,24]],[(5,[-2,4]),(6,[4,-2]),(6,[2,2]),(0,[0,0]),(0,[6,0]),(3,[0,6]),(0,[0,0]),(0,[0,0]),(0,[0,0])],
    [[(14641,0,[6,6,6,6]),(13310,0,[6,6,7,7]),(14641,0,[7,7,7,7]),(5324,0,[6,6,8,8]),(5324,0,[7,7,8,8]),(-5324,0,[8,8,8,8])],
     [(27,0,[5,5]),(-36,0,[6,6]),(-9,0,[7,7]),(18,0,[8,8])],
     [(30184,3,[5,6,6]),(76832,0,[4,7,7]),(24696,3,[5,7,7]),(21952,0,[4,8,8]),(27440,3,[5,8,8])],
     [(76832,0,[4,6,6]),(-2744,3,[5,6,6]),(-30184,3,[5,7,7]),(-43904,0,[4,8,8]),(-16464,3,[5,8,8])],
     [(864,0,[4,5]),(72,3,[6,6]),(-360,3,[7,7]),(-144,3,[8,8])],
     [(27,0,[4,4]),(-9,0,[6,6]),(-9,0,[7,7]),(-9,0,[8,8])],
     [(27,0,[3,3]),(18,0,[6,6]),(-9,0,[7,7]),(-36,0,[8,8])],
     [(9,0,[2]),(-3,6,[4]),(3,5,[5])],
     [(9,0,[1]),(-6,6,[4]),(-3,5,[5])],
     [(9,0,[0]),(3,5,[4]),(-3,6,[5])]]),
  (507,[[36,0,0],[18,108,54],[36,0,108]],[(6,[3,3]),(3,[3,9]),(0,[0,0]),(6,[3,-3]),(0,[6,0]),(0,[0,0]),(5,[0,6]),(0,[0,0]),(0,[0,0])],
    [[(27,0,[5,5]),(-36,0,[6,6]),(-9,0,[7,7]),(18,0,[8,8])],
     [(2106,5,[6,6,6]),(729,0,[4,7,7]),(1620,5,[6,7,7]),(-3645,0,[4,8,8]),(648,5,[6,8,8])],
     [(2916,0,[4,6]),(-648,5,[6,6]),(-162,5,[7,7]),(810,5,[8,8])],
     [(27,0,[4,4]),(-9,0,[6,6]),(-9,0,[7,7]),(-9,0,[8,8])],
     [(4,0,[3]),(-2,6,[4]),(-2,3,[6])],
     [(27,0,[2,2]),(9,0,[6,6]),(-18,0,[7,7]),(-18,0,[8,8])],
     [(4,0,[1]),(-2,3,[4]),(-2,6,[6])],
     [(4,0,[0]),(-2,6,[4]),(2,3,[6])]]),
  (508,[[6,12,6],[6,12,-30],[24,-24,24]],[(0,[0,0]),(0,[0,0]),(0,[0,0]),(0,[0,0]),(6,[1,1]),(5,[-2,4]),(3,[-3,3]),(0,[6,0]),(0,[0,6])],
    [[(4,0,[6]),(2,3,[7]),(-2,3,[8])],
     [(9,0,[5]),(3,5,[7]),(-6,5,[8])],
     [(36,0,[4]),(-6,6,[7]),(-6,6,[8])],
     [(27,0,[3,3]),(-18,0,[7,7]),(18,0,[7,8]),(-45,0,[8,8])],
     [(108,0,[2,2]),(-90,0,[7,7]),(36,0,[7,8]),(-90,0,[8,8])],
     [(27,0,[1,1]),(18,0,[7,7]),(-18,0,[7,8]),(-9,0,[8,8])],
     [(27,0,[0,0]),(-9,0,[7,7]),(-18,0,[7,8]),(18,0,[8,8])]]),
  (509,[[24,48,24],[24,48,96],[-12,-96,-120]],[(0,[0,0]),(0,[0,0]),(0,[0,0]),(5,[2,8]),(6,[2,2]),(0,[0,0]),(0,[6,12]),(0,[6,0]),(3,[0,6])],
    [[(1,0,[6]),(-1,0,[7]),(1,3,[8])],
     [(27,0,[5,5]),(-45,0,[7,7]),(72,3,[7,8]),(90,0,[8,8])],
     [(9,0,[4]),(-3,6,[7]),(3,5,[8])],
     [(9,0,[3]),(-3,5,[7]),(-6,6,[8])],
     [(27,0,[2,2]),(-9,0,[7,7]),(-18,3,[7,8]),(-36,0,[8,8])],
     [(27,0,[1,1]),(-9,0,[7,7]),(36,3,[7,8]),(18,0,[8,8])],
     [(27,0,[0,0]),(-36,0,[7,7]),(36,3,[7,8]),(45,0,[8,8])]]),
  (510,[[54,-108,54],[-72,216,-216],[18,-108,54]],[(3,[-3,9]),(0,[0,0]),(0,[0,0]),(0,[12,-18]),(6,[3,-3]),(0,[0,0]),(0,[6,0]),(5,[0,6]),(0,[0,0])],
    [[(343,0,[6,6]),(294,5,[6,7]),(-245,0,[7,7]),(-98,0,[8,8])],
     [(343,0,[5,5]),(392,5,[6,7]),(-441,0,[7,7]),(98,0,[8,8])],
     [(4,0,[4]),(-2,6,[6]),(-2,3,[7])],
     [(1,0,[3]),(-2,0,[6]),(-1,5,[7])],
     [(343,0,[2,2]),(-98,5,[6,7]),(-147,0,[7,7]),(-196,0,[8,8])],
     [(343,0,[1,1]),(196,5,[6,7]),(-49,0,[7,7]),(-294,0,[8,8])],
     [(4,0,[0]),(2,3,[6]),(-2,6,[7])]]),
  (511,[[-18,-108,-162],[-18,-108,-54],[72,216,216]],[(0,[0,0]),(0,[0,0]),(6,[3,3]),(0,[0,0]),(3,[3,9]),(5,[6,12]),(0,[0,0]),(0,[6,0]),(5,[0,6])],
    [[(4,0,[6,6]),(10,0,[7,7]),(-12,5,[7,8]),(-14,0,[8,8])],
     [(1,0,[5]),(-1,5,[7]),(-2,0,[8])],
     [(4,0,[4]),(-2,3,[7]),(-2,6,[8])],
     [(1,0,[3,3]),(-2,0,[7,7]),(2,5,[7,8]),(1,0,[8,8])],
     [(4,0,[2]),(-2,6,[7]),(2,3,[8])],
     [(1,0,[1,1]),(2,0,[7,7]),(-2,5,[7,8]),(-3,0,[8,8])],
     [(1,0,[0,0]),(1,0,[7,7]),(-2,5,[7,8]),(-2,0,[8,8])]]),
  (473,[[24,24,24],[24,24,-12],[-12,-48,-12]],[(4,[4,2]),(4,[-2,-4]),(4,[-2,2]),(0,[0,0]),(0,[0,0]),(0,[0,0]),(0,[6,6]),(0,[6,0]),(0,[0,6])],
    [[(27,0,[3,3]),(9,0,[7,7]),(36,0,[7,8]),(-18,0,[8,8])],
     [(27,0,[4,4]),(-18,0,[7,7]),(-18,0,[7,8]),(-18,0,[8,8])],
     [(27,0,[5,5]),(-45,0,[7,7]),(-72,0,[7,8]),(-18,0,[8,8])],
     [(9,0,[0]),(-6,4,[7]),(-3,4,[8])],
     [(9,0,[1]),(3,4,[7]),(6,4,[8])],
     [(9,0,[2]),(3,4,[7]),(-3,4,[8])],
     [(1,0,[6]),(-1,0,[7]),(-1,0,[8])]]),
  (769,[[72,-216,216],[72,-216,108],[36,-216,216]],[(0,[12,-18]),(0,[0,0]),(4,[6,-12]),(0,[6,-18]),(0,[0,0]),(4,[-6,6]),(0,[6,0]),(0,[0,0]),(4,[0,6])],
    [[(25,0,[6,6]),(-5,0,[7,7]),(-30,4,[6,8]),(25,0,[8,8])],
     [(1,0,[5]),(1,4,[6]),(-1,0,[8])],
     [(25,0,[4,4]),(-10,0,[7,7]),(-10,4,[6,8])],
     [(1,0,[3]),(-1,0,[6]),(1,4,[8])],
     [(1,0,[2]),(-1,4,[6]),(2,0,[8])],
     [(25,0,[1,1]),(5,0,[7,7]),(-20,4,[6,8])],
     [(1,0,[0]),(-2,0,[6]),(1,4,[8])]])]
def radMul (x y : Nat × Poly) : Nat × Poly :=
  (x.1 ^^^ y.1, scale (rad (x.1 &&& y.1)) (mul x.2 y.2))
def termValue (ls : List Poly) (rs : List (Nat × Poly)) (t : Term) : Nat × Poly :=
  let (a,b,l) := t
  (List.range 9).foldl (fun w i =>
    let n := l.count i
    let x := if n%2 == 0 then w else radMul w rs[i]!
    (List.range (n/2)).foldl (fun y _ => radMul y (0,ls[i]!)) x) (b,[a])
def checkRecord (d : Datum) : Bool :=
  let (id,v,rs,eqs) := d
  let ls := orderAS.map fun i => restrictTo v grid[i]!
  let r := supports[id-417]!
  let vec := fun (l : Poly) => (l[0]!,l[1]!,l[2]!)
  dot (vec v[0]!) (cross (vec v[1]!) (vec v[2]!)) != 0 &&
  (List.range 9).all (fun i =>
    if r.testBit i then (radMul rs[i]! rs[i]!).2 == ls[i]! else rs[i]!.2 == [0,0]) &&
  eqs.all fun eq =>
    let ts := eq.map (termValue ls rs)
    (eq.all fun t => t.2.2.length == eq.head!.2.2.length &&
      (List.range 9).all fun i => r.testBit i || t.2.2.count i % 2 == 0) &&
    (ts.all fun t => t.1 == ts.head!.1) &&
    ((ts.map Prod.snd).foldl plus []).all (· == 0)
theorem recordEquations : records.all checkRecord = true := by decide +kernel


-- Base lines of the first 416 records, one representative per grid orbit.
def planes : List Vec :=
  [(0,1,0),(0,2,1),(0,1,1),(2,0,-1),(2,1,1),(3,-1,-1),
   (1,0,0),(1,0,1),(1,-1,-1),(3,1,0)]
def images (l : Vec) : List Vec :=
  let (a,b,c) := l
  let v := [(a,b,c),(a,b,-c),(a,-b,c),(a,-b,-c)]
  v ++ v.map (fun (x,y,z) => (x,z,y))
def parallel (l k : Vec) : Bool := cross l k == (0,0,0)
def onLine (r : Nat) (l : Vec) : Bool :=
  let ps := (forms r).map (restrictTo (lineParam l))
  ps.all (fun p => p != [0,0] && ps.countP (propLin p) == 2)
def fromLines (r : Nat) := (planes.flatMap images).any (onLine r)
def missing := (sets 4).filter (fun r => tCount r == 0 && !fromLines r)
def rootsSupport (d : Datum) := asGrid supports[d.1-417]!
def conicClass (d : Datum) :=
  (d.2.2.1.map fun r => r.1).foldl (· ^^^ ·) 0
theorem sixSupport : (splitLines.flatten.all (fun l =>
    (planes.flatMap images).any (parallel l))) = true ∧
    ((records.drop 8).map rootsSupport) = [427,238] ∧
    ((records.drop 8).map conicClass) = [4,4] ∧
    ((records.drop 8).all fun d => (orbit (rep 15)).contains (rootsSupport d)) = true := by decide +kernel
theorem fourSupport :
  missing.length = 8 ∧ ((records.take 8).all fun d =>
    missing.contains (rootsSupport d - 16)) = true ∧
    ((records.take 8).map rootsSupport).eraseDups.length = 8 := by decide +kernel
end PicardBrauerCert.Picard

namespace PicardBrauerCert.Picard
-- Explicit Appendix A coefficient arrays in block-major, prime-minor order.
def appendix : List (List Poly) := [
  [[1,5,-25,-125],[1,7,-49,-343],[1,-25,275,-1331],[1,13,-169,-2197],[1,-19,323,-4913],[1,15,-285,-6859],[1,23,-529,-12167]],
  [[1,-1,-5,125],[1,9,63,343],[1,7,-77,-1331],[1,-9,-117,2197],[1,13,-221,-4913],[1,15,-285,-6859],[1,-7,-161,12167]],
  [[1,-5,-25,125],[1,-7,-49,343],[1,-25,275,-1331],[1,-13,-169,2197],[1,-19,323,-4913],[1,15,-285,-6859],[1,-23,-529,12167]],
  [[1,-4,-10,-100,625],[1,0,-98,0,2401],[1,0,-242,0,14641],[1,-36,598,-6084,28561],[1,-4,-442,-1156,83521],[1,0,-722,0,130321],[1,0,-1058,0,279841]],
  [[1,0,30,0,625],[1,-2,0,98,-2401],[1,2,0,-242,-14641],[1,10,0,-1690,-28561],[1,14,0,-4046,-83521],[1,12,38,4332,130321],[1,0,414,0,279841]],
  [[1,-2,0,50,-625],[1,-6,0,294,-2401],[1,-4,-154,-484,14641],[1,-16,78,-2704,28561],[1,-2,0,578,-83521],[1,-30,0,10830,-130321],[1,-64,1886,-33856,279841]],
  [[1,2,0,-50,-625],[1,2,0,-98,-2401],[1,12,198,1452,14641],[1,12,182,2028,28561],[1,14,0,-4046,-83521],[1,-14,0,5054,-130321],[1,-16,-322,-8464,279841]],
  [[1,-2,0,50,-625],[1,-4,-42,-196,2401],[1,-14,0,1694,-14641],[1,-4,-234,-676,28561],[1,-34,0,9826,-83521],[1,-36,646,-12996,130321],[1,-14,0,7406,-279841]],
  [[1,-2,0,50,-625],[1,-4,-42,-196,2401],[1,-14,0,1694,-14641],[1,-4,-234,-676,28561],[1,-34,0,9826,-83521],[1,-36,646,-12996,130321],[1,-14,0,7406,-279841]],
  [[1,2,0,-50,-625],[1,6,0,-294,-2401],[1,-4,-154,-484,14641],[1,16,78,2704,28561],[1,-2,0,578,-83521],[1,-30,0,10830,-130321],[1,64,1886,33856,279841]],
  [[1,-4,-10,-100,625],[1,0,-98,0,2401],[1,0,-242,0,14641],[1,-36,598,-6084,28561],[1,-4,-442,-1156,83521],[1,0,-722,0,130321],[1,0,-1058,0,279841]],
  [[1,3,-10,50,-375,-3125],[1,-11,-14,98,3773,-16807],[1,-3,-154,1694,3993,-161051],[1,-17,-182,2366,37349,-371293],[1,-17,-578,9826,83521,-1419857],[1,-55,1330,-25270,377245,-2476099],[1,9,-322,7406,-109503,-6436343]],
  [[1,-3,-10,-50,-375,3125],[1,-1,-42,-294,-343,16807],[1,-15,-110,1210,19965,-161051],[1,-23,130,1690,-50531,371293],[1,15,-34,578,-73695,-1419857],[1,-11,-570,10830,75449,-2476099],[1,-5,-414,-9522,-60835,6436343]],
  [[1,-3,-10,-50,-375,3125],[1,-3,42,-294,1029,-16807],[1,-9,-22,-242,-11979,161051],[1,-3,-130,-1690,-6591,371293],[1,-33,238,-4046,162129,-1419857],[1,-1,-342,-6498,-6859,2476099],[1,9,-322,7406,-109503,-6436343]],
  [[1,-3,-10,-50,-375,3125],[1,-11,-14,98,3773,-16807],[1,-21,110,1210,-27951,161051],[1,-13,-338,4394,28561,-371293],[1,-51,578,9826,-250563,1419857],[1,-19,-722,13718,130321,-2476099],[1,-69,1058,24334,-839523,6436343]],
  [[1,-10,-25,500,-625,-6250,15625],[1,-2,-49,196,-2401,-4802,117649],[1,-22,-121,5324,-14641,-322102,1771561],[1,-30,39,4732,6591,-856830,4826809],[1,-34,-289,19652,-83521,-2839714,24137569],[1,-26,-361,18772,-130321,-3388346,47045881],[1,-46,-529,48668,-279841,-12872686,148035889]],
  [[1,2,0,-50,-625],[1,-2,0,98,-2401],[1,-12,198,-1452,14641],[1,12,182,2028,28561],[1,14,0,-4046,-83521],[1,14,0,-5054,-130321],[1,16,-322,8464,279841]],
  [[1,-1,2,-10,125,-3125],[1,-3,58,-406,1029,-16807],[1,9,42,-462,-11979,-161051],[1,-7,-14,-182,-15379,371293],[1,-3,274,4658,-14739,1419857],[1,-5,-138,-2622,-34295,2476099],[1,-25,110,2530,-304175,6436343]],
  [[1,0,30,0,625],[1,2,0,-98,-2401],[1,-2,0,242,-14641],[1,10,0,-1690,-28561],[1,14,0,-4046,-83521],[1,-12,38,-4332,130321],[1,0,414,0,279841]],
  [[1,0,-27,0,675,0,-15625],[1,4,21,0,-1029,-9604,-117649],[1,-2,135,484,16335,-29282,1771561],[1,0,-59,0,9971,0,-4826809],[1,14,351,4964,101439,1169294,24137569],[1,14,-41,-2812,-14801,1824494,47045881],[1,0,-115,0,60835,0,-148035889]],
  [[1,3,-10,50,-375,-3125],[1,11,-14,-98,3773,16807],[1,3,-154,-1694,3993,161051],[1,-17,-182,2366,37349,-371293],[1,-17,-578,9826,83521,-1419857],[1,55,1330,25270,377245,2476099],[1,-9,-322,-7406,-109503,6436343]],
  [[1,-2,-25,100,-625,-1250,15625],[1,-12,69,0,-3381,28812,-117649],[1,-8,-187,0,22627,117128,-1771561],[1,18,-153,-6500,-25857,514098,4826809],[1,-34,-289,19652,-83521,-2839714,24137569],[1,-28,413,0,-149093,3648988,-47045881],[1,-32,-115,0,60835,8954912,-148035889]]]
def newtonCheck (i j : Nat) : Bool :=
  let v := appendix[i]![j]!
  (List.range traces[j]![i]!.length).all fun k =>
    let s := ((List.range (k+1)).map fun h => v[h]! * raw i j (k+1-h)).sum
    s + ((k : Int)+1)*v[k+1]! == 0
theorem allPolynomials : (List.range 22).all (fun i =>
    (List.range 7).all fun j => appendix[i]![j]! == frobenius i j &&
      newtonCheck i j) = true := by decide +kernel

-- One row per even mask: b₂, geometric genus, h¹¹, rank and posted rank.
def charRow (r : Nat) : List Nat :=
  let d := baseDim r
  let z := nodes r
  let g := pg r
  let i := (six ++ eight).findIdx fun b => (orbit b).contains r
  let a := if i < 16 then split[i]!.length else
    if i == 18 then 3 else if i == 19 then d else 0
  [d+z,g,d+z-2*g,z+a,z+a-(if r == 495 then 2 else 0)]
def charTotals (k : Nat) :=
  let rows := (sets k).map charRow
  (List.range 5).map fun i => (rows.map fun row => row[i]!).sum
theorem characterRanks : [0,2,4,6,8].map charTotals =
  [[9,0,9,9,9],[120,0,120,120,120],[198,0,198,198,198],
   [352,84,184,96,96],[87,27,33,3,1]] := by decide +kernel
end PicardBrauerCert.Picard
