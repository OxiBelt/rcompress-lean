import RCompress.Algorithms.PatchRun

namespace RCompress.Deflate.Splice.Patch
open Wire Align

variable {orig : Bytes} {xs ps qs : List Piece} {h : Bits} {cap edits : Nat} {e : Edit}

theorem shortest (loc : Located orig xs h) (hit : issue orig.toArray (scan 0 xs) cap edits = some e)
    (old : Permitted orig xs cap edits ps) : (e.apply orig).length ≤ (commit (xs++ps)).length := by
  rw [issues loc] at hit
  obtain ⟨_,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨_,other,le⟩ := realize loc old
  rw [ok,Option.some.injEq] at other
  rw [rewrite loc,other];exact le

theorem exact (loc : Located orig xs h) :
    (∃ e, issue orig.toArray (scan 0 xs) cap edits = some e) ↔
      ∃ ps, Permitted orig xs cap edits ps := by
  rw [issues loc,← admission loc]
  cases policy (endAt 0 xs) cap edits h <;> simp

theorem baseRoom (p : Nat) (a : Action) :
    endAt p (pieces p a) ≤ p+42 := by
  cases a <;> simp only [pieces,Align.fixedPrice,rawPrice,empty,ticks,padding] <;> omega

theorem limit (loc : Located orig xs h) (hit : policy (endAt 0 xs) cap edits h = some ps) :
    (render orig.toArray xs ps).tail.length ≤ if edits = 1 then 11 else 6 := by
  have length := appended (ps := ps) loc
  have valid := safe loc hit
  have start := good (ps := ps) loc
  have tie := Patch.edits (ps := ps) loc valid.boundary
  have old : price xs = orig.length := by
    have size := loc.size
    have low := loc.padding
    rw [price,pack_length]
    unfold endAt padding at *;omega
  rw [policy] at hit
  split at hit
  next => contradiction
  next =>
    split at hit
    next one =>
      obtain ⟨a,hint,rfl⟩ := Option.map_eq_some_iff.mp hit
      have le := Pad.bounded loc.padding hint
      dsimp only at le length tie
      rw [old] at le
      have cost := valid.changes
      unfold Edit.touched at tie
      rw [ite_eq_left one]
      omega
    next many =>
      obtain ⟨a,chosen,rfl⟩ := Option.map_eq_some_iff.mp hit
      have high := baseRoom (endAt 0 xs) a
      have edge := valid.boundary
      rw [append] at edge
      have eq := loc.size
      obtain ⟨_,_,shift⟩ := start
      dsimp only at length
      rw [Align.length,Splice.start] at length
      change _ = ceiling (endAt 0 (_++_)) at length
      rw [append,ceiling] at length
      rw [ite_eq_right many]
      omega

end RCompress.Deflate.Splice.Patch
