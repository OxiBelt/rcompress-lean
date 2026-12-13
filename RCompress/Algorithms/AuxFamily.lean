import RCompress.Algorithms.AuxIsolate

namespace RCompress.Brotli.Run.Aux.Factor
open Deflate.Describe.Joint (Tariff Amount fees)

structure Family (R : Nat → Tariff) (ws : List Nat) (t : Cells) : Prop where
  sound : ∀ j, j ≤ 32 → ∀ x, cell t j = some x →
    ∃ b < 6, Valid (R b) ws j x ∧ Trimmed x
  cover : ∀ j, j ≤ 32 → ∀ b < 6, ∀ y, Valid (R b) ws j y →
    ∃ x, cell t j = some x ∧ x.price ≤ y.price

def poolAt (T : Nat → Cells) (j : Nat) :=
  ((List.range 6).filterMap fun b => cell (T b) j).minOn? Choice.price

def merge (T : Nat → Cells) : Cells :=
  let tables := Array.ofFn fun i : Fin 6 => T i.val
  Array.ofFn fun j : Fin 33 =>
    (tables.toList.filterMap fun t => cell t j.val).minOn? Choice.price

variable {R : Nat → Tariff} {ws : List Nat} {T : Nat → Cells} {w j : Nat} {t : Cells}

theorem pool_eq (T : Nat → Cells) (size : j ≤ 32) :
    cell (merge T) j = poolAt T j := by
  have le : j < 33 := Nat.lt_succ_of_le size
  simp only [cell,merge,Array.getElem?_ofFn,le,↓reduceDIte,Option.join_some]
  rfl

theorem merged (all : ∀ b < 6, Correct (R b) ws (T b)) : Family R ws (merge T) := by
  constructor
  · intro j size x read
    rw [pool_eq T size] at read
    obtain ⟨b,mem,hit⟩ := List.mem_filterMap.mp (List.minOn?_mem read)
    have lt := List.mem_range.mp mem
    exact ⟨b,lt,(all b lt j size).sound _ hit⟩
  · intro j size b low y valid
    rw [pool_eq T size,poolAt]
    obtain ⟨x,hit,le⟩ := (all b low j size).cover _ valid
    have mem : x ∈ (List.range 6).filterMap (fun b => cell (T b) j) :=
      List.mem_filterMap.mpr ⟨b,List.mem_range.mpr low,hit⟩
    exact ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem mem),
      Nat.le_trans (List.apply_minOn_le_of_mem mem) le⟩

theorem row_read (f : Nat → Amount) (size : j ≤ 32) (t : Cells) :
    cell (makeRow f t) j = advance f t j := by
  have le : j < 33 := Nat.lt_succ_of_le size
  simp [cell,makeRow,le,reused]

theorem prepend (prev : Family R ws t) (f : Nat → Amount) (stable : ∀ b < 6, R b w = f) :
    Family R (w::ws) (makeRow f t) := by
  constructor
  · intro j size x read
    rw [row_read _ size] at read
    obtain ⟨d,mem,run⟩ := List.mem_filterMap.mp (List.minOn?_mem read)
    rw [tryWidth] at run
    split at run
    next fits =>
      obtain ⟨v,fee,more⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨c,hit,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      obtain ⟨b,low,ok,trim⟩ := prev.sound _ (by omega) _ hit
      rw [← stable b low] at fee
      exact ⟨b,low,extended (List.mem_range.mp mem) fits fee ok trim⟩
    next => contradiction
  · intro j size b low y valid
    rw [row_read _ size,advance]
    obtain ⟨d,v,x,small,fits,cost,tail,bound⟩ := extension_bound valid
    rw [stable b low] at cost
    obtain ⟨z,read,le⟩ := prev.cover _ (by omega) _ low _ tail
    have mem : extend j d v z ∈ (List.range 6).filterMap (tryWidth f t j) :=
      List.mem_filterMap.mpr ⟨d,List.mem_range.mpr small,by simp [tryWidth,fits,cost,read]⟩
    refine ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem mem),
      Nat.le_trans (List.apply_minOn_le_of_mem mem) (Nat.le_trans ?_ bound)⟩
    unfold extend
    split <;> simp only <;> omega

end RCompress.Brotli.Run.Aux.Factor
