import RCompress.Cost.AliasLearn

namespace RCompress.Deflate.Variant.Learn
open LZ Wire PrefixCode RCompress.Deflate.Dynamic

def merge (s : Nat) := if s = 285 then 284 else s

theorem high {n : Nat} (lo : 3 ≤ n) (hi : n ≤ 258) :
    lengthSymbol n = 285 ↔ n = 258 := by
  constructor
  · intro hit
    rw [lengthSymbol] at hit
    obtain ⟨band,atN,lower,_⟩ := Band.locate lengths_valid lo (show n < 259 by omega)
    have eq : lengths[28]? = some ⟨258,258,0⟩ := by decide +kernel
    rw [show Band.find n lengths = 28 by omega,eq,Option.some.injEq] at atN
    subst band
    exact Nat.le_antisymm hi lower
  · rintro rfl;exact last_index.1

variable {ts : List Token} {t : Token}

theorem merged (ok : permitted fixedLL fixedD (some t)) :
    Training.symbol (mapToken true t) = merge (Training.symbol t) := by
  cases t with
  | lit b =>
    have := b.toNat_lt
    rw [mapToken,Training.symbol,merge,ite_eq_right (show ¬b.toNat = 285 by omega)]
  | copy d n =>
    have eq : lengthSymbol 257 = 284 := by decide +kernel
    simp only [mapToken,Training.symbol,merge,high ok.1 ok.2.1,true_and]
    split <;> simp [eq]

theorem events (ok : Ready fixedLL fixedD ts) :
    Training.left (sample true ts) = (Training.left ts).map merge := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    obtain ⟨one,tail⟩ := ready_cons.mp ok
    specialize ih tail
    change Training.symbol (mapToken true a)::Training.left (sample true ts) =
      merge (Training.symbol a)::(Training.left ts).map merge
    rw [ih,merged one]

theorem count (ok : Ready fixedLL fixedD ts) :
    (Training.left ts).count 285 = count258 ts := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    obtain ⟨one,tail⟩ := ready_cons.mp ok
    change (Training.symbol a::Training.left ts).count 285 = _
    simp only [List.count_cons,ih tail,beq_iff_eq]
    cases a with
    | lit b =>
      have := b.toNat_lt
      rw [Training.symbol,ite_eq_right (show ¬b.toNat = 285 by omega)]
      rfl
    | copy d n =>
      simp only [Training.symbol,high one.1 one.2.1,count258]
      split <;> rfl

theorem freq {i : Nat} (small : i < 285) (xs : List Nat) :
    (xs.map merge).count i = xs.count i + if i = 284 then xs.count 285 else 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.count_cons,ih,beq_iff_eq,merge]
    grind

theorem restrict (ok : Ready fixedLL fixedD ts) :
    Training.llCount (sample true ts) = min 285 (Training.llCount ts) := by
  obtain ⟨msg,path⟩ := witness ok (List.replicate 32768 0)
    (by rw [List.length_replicate];exact Nat.le_refl _)
  have bound := Training.left_range path
  have eq (k : Nat) (le : k < 285) : Training.lastUsed 257 ((Training.left ts).map merge) ≤ k ↔
      Training.lastUsed 257 (Training.left ts) ≤ k := by
    rw [Training.extent_le,Training.extent_le,List.forall_mem_map]
    have each (s : Nat) : merge s < k ↔ s < k := by unfold merge;split <;> omega
    simp only [each]
  have cap : Training.lastUsed 257 ((Training.left ts).map merge) ≤ 285 := by
    rw [Training.extent_le,List.forall_mem_map]
    refine ⟨by decide,?_⟩
    intro s mem
    have := bound _ mem
    unfold merge;split <;> omega
  rw [Training.llCount,Training.llCount,Training.extent,Training.extent,events ok]
  generalize Training.lastUsed 257 ((Training.left ts).map merge) = a at *
  generalize Training.lastUsed 257 (Training.left ts) = b at *
  by_cases small : a < 285
  · have := (eq a small).mp (Nat.le_refl _)
    have := (eq b (by omega)).mpr (Nat.le_refl _)
    omega
  · have := (eq 284 (by decide))
    omega

end RCompress.Deflate.Variant.Learn
