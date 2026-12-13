import RCompress.Formats.Brotli.Resume.Steps

namespace RCompress.Brotli.Resume
open Wire

def KindBound : Kind → Prop
  | .done => True
  | .metadata n => n ≤ 16777216
  | .raw n | .coded n => 0 < n ∧ n ≤ 16777216

theorem skipSize {n : Nat} {bs r : Bits} (ok : skipped.run bs = some (n,r)) : n ≤ 16777216 := by
  rw [skipped,Grammar.run_bind] at ok
  obtain ⟨⟨b,x⟩,_,next⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at next;split at next
  · contradiction
  rw [Grammar.run_bind] at next
  obtain ⟨⟨i,y⟩,got,after⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,field,_⟩ := (Grammar.run_iff ..).mp got
  have small : i < 4 := (field_iff.mp field).1
  dsimp only at after;split at after
  · cases after;decide
  rw [Grammar.run_bind] at after
  obtain ⟨⟨t,_⟩,read,more⟩ := Option.bind_eq_some_iff.mp after
  dsimp only at more;split at more
  · contradiction
  cases more
  obtain ⟨_,digits,_⟩ := (Grammar.run_iff ..).mp read
  have lo := (field_iff.mp digits).1
  have hi := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8*i ≤ 24);omega

theorem detailsSize {last : Bool} {h : Header} {bs r : Bits}
    (ok : (details last).run bs = some (h,r)) : KindBound h.kind := by
  rw [details,Grammar.run_bind] at ok
  obtain ⟨⟨i,y⟩,got,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,field,_⟩ := (Grammar.run_iff ..).mp got
  have small : i < 4 := (field_iff.mp field).1
  dsimp only at next;split at next
  · rw [Grammar.run_bind] at next
    obtain ⟨⟨_,_⟩,skippedData,eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq;exact skipSize skippedData
  next shorter =>
    rw [Grammar.run_bind] at next
    obtain ⟨⟨x,_⟩,read,more⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨_,digits,_⟩ := (Grammar.run_iff ..).mp read
    have lo := (field_iff.mp digits).1
    have hi := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16+4*i ≤ 24)
    have fit : 0 < x+1 ∧ x+1 ≤ 16777216 := by omega
    dsimp only at more;split at more
    · contradiction
    split at more
    · cases more;exact fit
    rw [Grammar.run_bind] at more
    obtain ⟨⟨_,_⟩,_,tag⟩ := Option.bind_eq_some_iff.mp more
    dsimp only at tag;split at tag <;> cases tag <;> exact fit

theorem headerSize {h : Header} {bs : Bits} (ok : header.accepts h bs) :
    KindBound h.kind ∧ h.size ≤ 16777216 := by
  suffices yes : KindBound h.kind by
    refine ⟨yes,?_⟩
    rw [Header.size];split <;> simp_all [KindBound]
  have read := header.run_append ok []
  rw [header,Grammar.run_bind] at read
  obtain ⟨⟨_,_⟩,_,next⟩ := Option.bind_eq_some_iff.mp read
  dsimp only at next;split at next
  · rw [Grammar.run_bind] at next
    obtain ⟨⟨_,_⟩,_,more⟩ := Option.bind_eq_some_iff.mp next
    dsimp only at more;split at more
    · cases more;trivial
    · exact detailsSize more
  · exact detailsSize next

def Stage.Within (s : Stage) := s.demand ≤ s.produced+16777216

theorem Step.block {p : Nat} {u v : Stage} {a : Bits} (step : Step p u v a)
    (ok : u.Within) :
    v.Within ∧ v.produced ≤ u.produced+16777216 := by
  have grows := step.grows
  unfold Stage.Within at *
  cases step with
  | head hd =>
    have := (headerSize hd).2
    simp only [Stage.demand,Stage.produced,Header.size] at *
    omega
  | issue _ _ _ act le =>
    simp only [Stage.demand,Stage.produced] at *
    omega
  | raw xs =>
    have := xs.1
    rw [after_demand,after_produced]
    simp only [Stage.demand,Stage.produced,Header.size,History.put,Array.size_append,
      List.size_toArray] at *
    omega
  | empty | skip | close =>
    rw [after_demand,after_produced]
    simp [Stage.produced]
  | init | codes => simp [Stage.produced,Stage.demand,Header.size] at * <;> omega

end RCompress.Brotli.Resume
