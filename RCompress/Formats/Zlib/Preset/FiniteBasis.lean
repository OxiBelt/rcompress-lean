import RCompress.Formats.Zlib.Preset.PairDecision

import RCompress.Formats.Zlib.DirectHeader

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Signature

structure Query where
  head : Header
  raw : Nat
  credit : Nat

def Query.Valid (q : Query) := q.head.Valid ∧ q.head.preset
def Query.demand (q : Query) := Signature.demand q.head.info q.raw q.credit
def Query.Agrees (q : Query) (d e : Bytes) := Compatible q.head q.raw q.credit d e

theorem test {q : Query} (ok : q.Valid) (d e : Bytes) :
    q.Agrees d e ↔ q.demand ≤ tag d e := by
  rw [Query.Agrees,←exact ok.1 ok.2,matchesQuery,decide_eq_true_eq];rfl

def query (i : Fin 11) : Query :=
  let info : Fin 8 := ⟨i.val-3,by have := i.isLt;omega⟩
  let limit := if i.val = 0 then 0 else if i.val = 1 then 2 else if i.val = 2 then 3 else 5
  ⟨Opening.Direct.sample info true,limit,3⟩

theorem valid (i : Fin 11) : (query i).Valid :=
  ⟨Opening.Direct.valid _ true,rfl⟩

theorem value : ∀ i : Fin 11, (query i).demand = i.val := by decide +kernel

def SameAnswers (a b c d : Bytes) :=
  ∀ q : Query, q.Valid → (q.Agrees a b ↔ q.Agrees c d)

theorem indistinguishable (x y z t : Bytes) :
    SameAnswers x y z t ↔ tag x y = tag z t := by
  constructor
  · intro eq
    have threshold (i : Fin 11) : i.val ≤ tag x y ↔ i.val ≤ tag z t := by
      have h := eq _ (valid i)
      rwa [test (valid i),test (valid i),value] at h
    exact Nat.le_antisymm
      ((threshold ⟨tag x y,size x y⟩).mp (Nat.le_refl _))
      ((threshold ⟨tag z t,size z t⟩).mpr (Nat.le_refl _))
  · intro same q ok
    rw [test ok,test ok,same]

end Signature

end RCompress.Zlib.Preset
