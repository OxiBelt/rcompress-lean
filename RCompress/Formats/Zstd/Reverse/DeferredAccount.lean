import RCompress.Formats.Zstd.Reverse.DeferredBound
import RCompress.Formats.Zstd.Reverse.RepeatShift
import RCompress.Formats.Zstd.Reverse.AnchorAttainment

namespace RCompress.Zstd.Backward.Deferred
open LZ Anchor RCompress.Zstd.Seq

def finish (r : Repeats) (l : Nat) (ts : List Token) :=
  (report ts).paid + due (pending ts) r l

theorem collect_eq (d : Nat) (ts : List Token) (r : Repeats) (l : Nat) :
    let x := collect d (pending ts)
    x.2 + due x.1 r l = due (pending ts) (Zstd.move r d) 0 :=
  Deferred.agrees (ordered ts).1 d r l

theorem literal_rule (r : Repeats) (l : Nat) (b : UInt8) (ts : List Token) :
    finish r l (.lit b::ts) = finish r (l+1) ts := by
  change 0+(report ts).paid + due (literal (pending ts)) r l = _
  rw [Nat.zero_add,step]
  rfl

theorem copy_rule (r : Repeats) (l d n : Nat) (ts : List Token) :
    finish r l (.copy d n::ts) =
      charge (Joined.count ts == 0) (least r ⟨l,d⟩) + finish (Zstd.move r d) 0 ts := by
  let tail := pending ts
  let x := collect d tail
  change x.2 + (report ts).paid + due (Entry.start d tail.isEmpty::x.1) r l = _
  have eq : x.2 + due x.1 r l = due tail (Zstd.move r d) 0 := collect_eq d ts r l
  have first : (Entry.start d tail.isEmpty).pay r l =
      charge (Joined.count ts == 0) (least r ⟨l,d⟩) := by
    rw [Entry.origin,show tail.isEmpty = _ from terminal ts]
  change x.2+(report ts).paid + ((Entry.start d tail.isEmpty).pay r l + due x.1 r l) =
      _ + ((report ts).paid + due tail (Zstd.move r d) 0)
  omega

theorem amount_eq (l : Nat) (ts : List Token) : (asks l ts).length = Joined.count ts := by
  induction ts generalizing l with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | lit => exact ih _
    | copy => rw [asks,List.length_cons,ih,Joined.count]

theorem exact (r : Repeats) (l : Nat) (ts : List Token) :
    finish r l ts = offsetPrice (predict r (asks l ts)) := by
  induction ts generalizing r l with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | lit => exact (literal_rule ..).trans (ih _ _)
    | copy d n =>
      rw [copy_rule,ih,asks,predict,Anchor.head _ _ _ (Anchor.size ..)]
      have mark : (asks 0 ts).isEmpty = (Joined.count ts == 0) := by
        apply Bool.eq_iff_iff.mpr
        rw [List.isEmpty_iff,← List.length_eq_zero_iff,amount_eq,beq_iff_eq]
      rw [mark]

end RCompress.Zstd.Backward.Deferred
