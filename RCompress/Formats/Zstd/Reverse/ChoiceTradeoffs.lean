import RCompress.Formats.Zstd.Reverse.ChoiceFrames
import RCompress.Formats.Zstd.Joint.FrameSearch
import RCompress.Formats.Zstd.Joint.ContextSolver

namespace RCompress.Zstd.Backward.Search.Compare
open LZ Wave Joint Zstd.Joined

def full (r : Joined.Request) := Wire.Available (Wire.fresh r) r.work.domain

variable {r : Joined.Request} {p : Price} {ts : List Token} {v : Bytes}

theorem identity (qs : List Sequence) : retag qs (qs.map Sequence.offset) = qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => exact congrArg (q::·) ih

def raw (ts : List Token) := (Group.groups 0 ts).map Sequence.offset

theorem spell {h : Bytes} (ok : Expands Group.limits h ts v) (start : Repeats) (l : Nat) :
    Realizes start (asks l ts) ((Group.groups l ts).map Sequence.offset)
      (Group.endpoint start (Group.groups l ts)) := by
  induction ok generalizing start l with
  | nil => exact .nil _
  | @cons h tok ts a b head _ ih =>
    cases tok with
    | lit c => exact ih _ _
    | copy d k =>
      have step := (alias_iff.mp (raw_alias start l head.2.2.1)).1
      exact .cons step rfl (ih _ _)

theorem stored (ts : List Token) : serialize ts (raw ts) = Stored.body ts := by
  rw [serialize,raw,identity];rfl

theorem physical (ok : Stored.Physical r p) (start : Repeats) :
    Search.Physical ⟨r,start⟩ r.work.domain p := by
  obtain ⟨ts,legal,size,ready⟩ := ok
  exact ⟨ts,legal,_,_,spell legal start 0,by change (serialize ts (raw ts)).length = _;rw [stored,size],ready⟩

theorem subset (ok : Stored.Wire.Available r p) : full r p := by
  rcases ok with h|⟨q,real,small,rfl⟩
  · exact .inl h
  · exact .inr ⟨_,physical real Zstd.initial,small,rfl⟩

theorem improve (s : Solver) (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (deep : r.work.Full) (ok : Stored.Wire.FramePrice r p) :
    ∃ a ∈ Wire.options s (Wire.fresh r), Under (Wire.framed r a) p := by
  obtain ⟨q,old,rfl⟩ := ok
  have yes := s.full (r := Wire.fresh r) wide small deep
  obtain ⟨x,hit,n,i⟩ := Project.covers (Wire.fee (Wire.fresh r))
    (Wire.below (fun _ h => h) yes small) (subset old)
  exact ⟨x,hit,Nat.add_le_add_left n _,i⟩

end RCompress.Zstd.Backward.Search.Compare
