import RCompress.Cost.FlagEdits

namespace RCompress.Deflate.Splice.Patch
open Wire Align

structure Permitted (orig : Bytes) (xs : List Piece) (cap edits : Nat) (ps : List Piece) : Prop where
  blocks : Parts .complete ps []
  limit : ps.length ≤ cap
  boundary : endAt 0 (xs++ps)%8 = 0
  changes : (changed orig (commit (xs++ps))).length ≤ edits

def policy (p cap edits : Nat) (h : Bits) :=
  if edits = 0 then none
  else if edits = 1 then (Pad.pick p cap h).map (Pad.code p h)
  else (Align.select p cap).map (pieces p)

variable {orig : Bytes} {xs ps : List Piece} {h : Bits} {cap edits : Nat}

theorem safe (loc : Located orig xs h)
    (hit : policy (endAt 0 xs) cap edits h = some ps) : Permitted orig xs cap edits ps := by
  rw [policy] at hit
  split at hit
  next => contradiction
  next nz =>
    split at hit
    next one =>
      obtain ⟨m,found,rfl⟩ := Option.map_eq_some_iff.mp hit
      have ok := Pad.valid loc.padding found
      have bound := Pad.aligned ok
      exact ⟨ok.valid,ok.count,bound,by rw [(exactCount loc bound).1.mpr ok.agrees,one];omega⟩
    next many =>
      obtain ⟨a,found,rfl⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨_,le,last⟩ := Align.member found
      have aligned : endAt 0 (xs++pieces (endAt 0 xs) a)%8 = 0 := by rw [append];exact last
      refine ⟨legitimate ..,le,aligned,?_⟩
      have count := exactCount loc aligned
      dsimp only at count
      by_cases keep : Pad.matchBits h (before (endAt 0 xs) (pieces (endAt 0 xs) a))
      · rw [count.1.mpr keep];omega
      · rw [count.2.mpr keep];omega

theorem cheaper {ys : List Piece} (cost : endAt (endAt 0 xs) ps ≤ endAt (endAt 0 xs) ys) :
    (commit (xs++ps)).length ≤ (commit (xs++ys)).length := by
  rw [Align.length,Align.length,start,start]
  change ceiling (endAt 0 (xs++ps)) ≤ ceiling (endAt 0 (xs++ys))
  rw [append,append];unfold ceiling;omega

theorem realize (loc : Located orig xs h) (old : Permitted orig xs cap edits ps) :
    ∃ qs, policy (endAt 0 xs) cap edits h = some qs ∧
      (commit (xs++qs)).length ≤ (commit (xs++ps)).length := by
  have quota := old.changes
  have forced := List.length_pos_iff.mpr (List.ne_nil_of_mem (flagged loc old.boundary))
  have aligned := old.boundary
  rw [append] at aligned
  rw [policy,ite_eq_right (by omega : edits ≠ 0)]
  split
  next one =>
    have keep := (exactCount loc old.boundary).1.mp (by omega)
    have ok : Pad.Fits (endAt 0 xs) cap h ps := ⟨old.blocks,old.limit,aligned,keep⟩
    obtain ⟨m,found⟩ := (Pad.possible loc.padding).mpr ⟨_,ok⟩
    have le := Pad.optimal loc.padding found ok
    exact ⟨_,by rw [found,Option.map_some],cheaper (Nat.add_le_add_left le _)⟩
  next =>
    obtain ⟨a,found,le⟩ := Align.capped old.blocks old.limit aligned
    exact ⟨_,by rw [found,Option.map_some],cheaper le⟩

theorem admission (loc : Located orig xs h) :
    (∃ ps, policy (endAt 0 xs) cap edits h = some ps) ↔
      ∃ ps, Permitted orig xs cap edits ps :=
  ⟨fun ⟨_,hit⟩ => ⟨_,safe loc hit⟩,
    fun ⟨_,ok⟩ => let ⟨_,hit,_⟩ := realize loc ok; ⟨_,hit⟩⟩

end RCompress.Deflate.Splice.Patch
