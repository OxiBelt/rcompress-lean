import RCompress.Formats.Zstd.Reverse.ChoiceCorrect

namespace RCompress.Zstd.Backward.Search
open LZ Wave Joint

def Available (u : Bool) (n : Nat) (start : Repeats) (xs : List Tagged) :=
  ∃ z, (tariff u n start).Encodes (tokens xs) z ∧ path (tokens xs) z = xs

variable {u : Bool} {n l b : Nat} {start r t : Repeats} {xs : List Tagged} {v : Bytes}

theorem step {x : Tagged} (next : Available u n start xs)
    (current : Runs r l (x::xs) t) : Available u n start (x::xs) := by
  obtain ⟨z,enc,trace⟩ := next
  have key := (recover enc).2.2
  rw [trace] at key
  have here := (exact_domain r l _).mpr ⟨t,current⟩
  obtain ⟨tok,tag⟩ := x
  rw [compile,← key] at here
  have offered := enough here u n start
  exact ⟨_,Tariff.Encodes.cons enc offered,congrArg ((tok,tag)::·) trace⟩

theorem builds (u : Bool) (n : Nat) (start : Repeats) (valid : Runs r l xs t) :
    Available u n start xs := by
  induction valid with
  | nil => exact ⟨_,.empty,rfl⟩
  | lit b ok ih => exact step ih (.lit b ok)
  | copy len trans eq valid ih => exact step ih (.copy len trans eq valid)

theorem accepts_all (u : Bool) (source : Expands Group.limits [] (tokens xs) v)
    (ok : Runs start 0 xs t) :
    ∃ z, (tariff u v.length start).Encodes (tokens xs) z ∧ path (tokens xs) z = xs ∧
      (tariff u v.length start).close z = some (price u xs) := by
  obtain ⟨z,enc,trace⟩ := builds u v.length start ok
  obtain ⟨state,amount⟩ := ledger source (Nat.le_refl _) enc
  rw [Nat.sub_self,trace] at state
  rw [trace] at amount
  refine ⟨z,enc,trace,closure.mpr ⟨?_,?_⟩⟩
  · rw [state]
    exact (exact_domain ..).mpr ⟨_,ok⟩
  · rw [finish,state,← Nat.add_assoc,amount,final]

theorem exact {ts : List Token} (source : Expands Group.limits [] ts v) :
    (tariff u v.length start).Prices ts b ↔
    ∃ xs t, tokens xs = ts ∧ Runs start 0 xs t ∧ price u xs = b := by
  constructor
  · rintro ⟨z,enc,endPrice⟩
    obtain ⟨⟨t,live⟩,eq⟩ := correct source enc endPrice
    exact ⟨_,t,(recover enc).1,live,eq⟩
  · rintro ⟨xs,t,rfl,ok,rfl⟩
    obtain ⟨z,enc,_,fee⟩ := accepts_all u source ok
    exact ⟨z,enc,fee⟩

end RCompress.Zstd.Backward.Search
