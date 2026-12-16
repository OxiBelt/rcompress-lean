import RCompress.Formats.Zstd.Reverse.AnchorPayload

namespace RCompress.Zstd.Backward.Anchor
open LZ RCompress.Zstd.Quotient RCompress.Zstd.Seq

def floorPrice (r : Repeats) (ts : List Token) :=
  let s := tally (groups r 0 ts)
  let bit := if clean r (asks 0 ts) then 0 else 1
  literalSize (Group.pool ts) + sectionSize {s with bits := s.bits+bit}

def probe (r : Repeats) (ts : List Token) : Option Assignment :=
  if clean r (asks 0 ts) then some (values r ts,anchor r (asks 0 ts))
  else if Joined.Stored.measured ts = floorPrice r ts then
    some (Search.Compare.raw ts,Group.endpoint r (Group.groups 0 ts))
  else none

variable {r t : Repeats} {ts : List Token} {v : Bytes} {vs : List Nat}

theorem floor_le (legal : Expands Group.limits [] ts v)
    (small : v.length ≤ 131072) (ok : Realizes r (asks 0 ts) vs t) :
    floorPrice r ts ≤ (Search.serialize ts vs).length := by
  have direct := Search.Compare.spell legal r 0
  have length := direct.length.symm.trans (List.length_map ..)
  have len := (size r (asks 0 ts)).trans length
  have shift := offset len (ok.length.trans length)
  have sharp := sharpen ok
  have state := (invariant ((without_retag _ _ len).trans
    (without_retag _ _ (ok.length.trans length)).symm)).2.1
  rw [← Floor.measured legal ok small,floorPrice,spelling,Floor.measure]
  apply Nat.add_le_add_left
  simp only [sectionSize,state]
  split <;> omega

theorem correct (legal : Expands Group.limits [] ts v)
    (small : v.length ≤ 131072) (hit : probe r ts = some (vs,t)) :
    Realizes r (asks 0 ts) vs t ∧ (Search.serialize ts vs).length = floorPrice r ts := by
  unfold probe at hit
  split at hit
  next valid =>
    cases hit
    have real := success (Anchor.legal legal 0) valid
    refine ⟨real,?_⟩
    rw [values,← Floor.measured legal real small]
    simp only [floorPrice,valid,ite_true,Nat.add_zero]
    exact (formula r ts).symm
  next =>
    split at hit
    next eq =>
      cases hit
      exact ⟨Search.Compare.spell legal r 0,by rw [Search.Compare.stored,← Joined.Stored.stored legal small,eq]⟩
    next => contradiction

theorem minimum_bytes (legal : Expands Group.limits [] ts v)
    (small : v.length ≤ 131072) (hit : probe r ts = some (vs,t)) :
    ∀ ws s, Realizes r (asks 0 ts) ws s →
      (Search.serialize ts vs).length ≤ (Search.serialize ts ws).length := by
  intro ws s ok
  rw [(correct legal small hit).2]
  exact floor_le legal small ok

end RCompress.Zstd.Backward.Anchor
