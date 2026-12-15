import PicardBrauerCert.Picard9of9
import PicardBrauerCert.BrauerManin

namespace PicardBrauerCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def columnSum (j : Nat) : Nat :=
  (([0,2,4,6,8].map Picard.charTotals).map fun r => r[j]!).sum

theorem divisorCounts :
    columnSum 0 = 766 ∧ columnSum 3 = 426 ∧ columnSum 4 = 424 := by
  unfold columnSum
  rw [Picard.characterRanks]
  decide

def curveSigns (i : Nat) : List Int :=
  if i < 16 then Picard.split[i]! else
  if i == 18 then Picard.split[21]! ++ Picard.split[20]! else []

theorem sameInputs :
    Brauer.inputs = (List.range 19).map (fun i =>
      (Picard.rep i, (curveSigns i).map Brauer.cls)) := by decide +kernel

open Brauer

def ranks (t : Nat) := (row t)[3]!

theorem rankTable : family.map ranks =
    [[426,222,60],[150,82,36],[164,86,22],[157,86,27],
     [56,30,12],[61,32,9],[54,31,11],[57,32,7],
     [60,33,3],[56,32,12],[54,30,16],[58,36,10]] := by
  simp only [family, List.map_cons, List.map_nil, ranks,
    rank511.1, rank495.1, rank383.1, rank510.1, rank382.1, rank351.1,
    rank367.1, rank319.1, rank381.1, rank506.1, rank494.1, rank254.1]
  decide

theorem evaluationSpanOrders :
    family.map spanRank = [8,8,2,4,2,1,2,1,1,2,4,2] := lower

def agrees (i : Nat) (w : Witness) : Bool :=
  let j := Picard.primes.idxOf w.1
  j < 7 && w.2.1 == Picard.appendix[i]![j]!

theorem fixedSpaceTest :
    frob.length = 22 ∧
    ((List.range 22).all fun i =>
      let (l,u,v) := frob[i]!
      l == Picard.split[i]! && agrees i u && agrees i v) = true ∧
    (frob.all fun (l,u,v) =>
      u.1 != v.1 && hit l u && hit l v) = true :=
  ⟨noFixed.1, by decide +kernel, noFixed.2⟩

end PicardBrauerCert
