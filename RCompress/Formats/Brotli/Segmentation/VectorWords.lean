import RCompress.Formats.Brotli.Segmentation.GatherByte

namespace RCompress.Brotli.Segment

namespace Lane

def render (op : Rewrite) (every : Bool) (xs : Array UInt8) (marks : Array Bool) : Bytes :=
  List.ofFn fun i : Fin xs.size => (atByte op every xs marks i.val).getD 0

theorem scalar {op : Rewrite} {every : Bool} {xs : Bytes} {marks : List Bool}
    (right : marks = flags op 0 xs) :
    render op every xs.toArray marks.toArray = applyUnits op every xs := by
  subst marks
  apply List.ext_getElem
  · simp [render,units_length]
  · intro i lo hi
    have inRange : i < xs.length := by simpa [units_length] using hi
    simp only [render,List.getElem_ofFn,gather op every inRange,List.getElem?_eq_getElem hi,
      Option.getD_some]

def gatherSize (op : Rewrite) (xs : Array UInt8) (marks : Array Bool) (i : Nat) :=
  (fragment op xs (anchor marks i)).length

def reads (op : Rewrite) (xs : Bytes) :=
  ((List.range xs.length).map (gatherSize op xs.toArray (flags op 0 xs).toArray)).sum

theorem bounded (op : Rewrite) (xs : Bytes) :
    xs.length ≤ reads op xs ∧ reads op xs ≤ 4*xs.length := by
  let cost := gatherSize op xs.toArray (flags op 0 xs).toArray
  have bound (ids : List Nat) (ok : ∀ i ∈ ids, i < xs.length) :
      ids.length ≤ (ids.map cost).sum ∧ (ids.map cost).sum ≤ 4*ids.length := by
    induction ids with
    | nil => simp
    | cons i rest ih =>
      obtain ⟨now,more⟩ := List.forall_mem_cons.mp ok
      have hi := radius op now
      have small : cost i ≤ 4 := hi.2.2.1
      have pos : 0 < cost i := by
        have x := hi.1
        have y := hi.2.1
        unfold cost gatherSize
        omega
      have := ih more
      rw [List.length_cons,List.map_cons,List.sum_cons]
      omega
  simpa only [reads,cost,List.length_range] using
    bound (List.range xs.length) (fun _ h => List.mem_range.mp h)

theorem limits :
    reads (.shift 1) (List.replicate 28 240) = 112 ∧
    reads (.shift 1) (List.replicate 28 65) = 28 := by decide +kernel

end Lane

end RCompress.Brotli.Segment
