import RCompress.Formats.Deflate.DSideModel

namespace RCompress.Deflate.Describe.Pulse.Flank

structure Site where
  start : Nat
  width : Nat
  more : Nat
  offset : Nat
  deriving Repr, DecidableEq, BEq, Inhabited

/-- At absolute offset k+i the source contains the indicated maximal run. -/
structure Slice (xs : List Nat) (k i : Nat) (s : Site) (before after : List Nat) : Prop where
  data : xs = before ++ List.replicate (s.more+1) s.width ++ after
  beginAt : s.start = k+before.length
  locate : i = before.length+s.offset
  inside : s.offset ≤ s.more
  left : before.getLast? ≠ some s.width
  right : after.head? ≠ some s.width

def line (k : Nat) (b : Batch) :=
  (List.range b.size).map fun i => Site.mk k b.value b.more i

def plan (k : Nat) : List Batch → List Site
  | [] => []
  | b::bs => line k b ++ plan (k+b.size) bs

def table (xs : List Nat) := (plan 0 (batches xs)).toArray

theorem line_size (k : Nat) (b : Batch) : (line k b).length = b.size := by simp [line]

theorem capacity (k : Nat) (bs : List Batch) :
    (plan k bs).length = (bs.map Batch.size).sum := by
  induction bs generalizing k with
  | nil => rfl
  | cons b bs ih => rw [plan,List.length_append,line_size,ih,List.map_cons,List.sum_cons]

theorem space (xs : List Nat) : (table xs).size = xs.length := by
  rw [table,List.size_toArray,capacity,Joint.batch_size]

end RCompress.Deflate.Describe.Pulse.Flank

namespace RCompress.Deflate.Describe.Pulse.Flank

variable {s : Site} {xs a z : List Nat} {k i w m : Nat}

theorem join {ys : List Nat} (data : xs = List.replicate (m+1) w ++ ys)
    (stop : ys.head? ≠ some w) (hit : Slice ys (k+(m+1)) (i-(m+1)) s a z)
    (past : m+1 ≤ i) :
    Slice xs k i s (List.replicate (m+1) w ++ a) z := by
  obtain ⟨shape,start,place,ok,left,right⟩ := hit
  constructor
  · rw [data,shape,List.append_assoc,List.append_assoc,List.append_assoc]
  · rw [List.length_append,List.length_replicate];omega
  · rw [List.length_append,List.length_replicate];omega
  · exact ok
  · rw [List.getLast?_append]
    cases a with
    | nil =>
      rw [shape,List.nil_append,List.replicate_succ,List.cons_append,List.head?_cons] at stop
      simpa [List.getLast?_replicate] using Ne.symm stop
    | cons u us => simpa using left
  · exact right

theorem suffix (u : Nat) (us : List Nat) :
    u::us = List.replicate (span u us + 1) u ++ us.drop (span u us) := by
  rw [List.replicate_succ,List.cons_append];exact congrArg (u::·) (after u us).1

theorem line_valid (k : Nat) (b : Batch) (i : Nat) (lt : i < b.size) :
    (line k b)[i]? = some ⟨k,b.value,b.more,i⟩ := by
  rw [line,List.getElem?_map,List.getElem?_range lt];rfl

end RCompress.Deflate.Describe.Pulse.Flank

namespace RCompress.Deflate.Describe.Pulse.Flank

theorem identifies (xs : List Nat) (k i : Nat) (s : Site)
    (hit : (plan k (batches xs))[i]? = some s) : ∃ a b, Slice xs k i s a b := by
  cases xs with
  | nil => simp [batches,plan] at hit
  | cons u us =>
    let x := Batch.mk u (span u us)
    let rest := us.drop x.more
    rw [batches,plan] at hit
    change (line k x ++ plan (k+x.size) (batches rest))[i]? = some s at hit
    by_cases first : i < x.size
    · rw [List.getElem?_append_left (by rw [line_size];exact first),
        line_valid k x _ first] at hit
      cases hit
      exact ⟨[],rest,suffix u us,by simp,by simp,Nat.le_of_lt_succ first,
        by simp,(after u us).2⟩
    · rw [List.getElem?_append_right (by rw [line_size];omega),line_size] at hit
      obtain ⟨a,b,ok⟩ := identifies rest (k+x.size) (i-x.size) s hit
      exact ⟨_,_,join (suffix u us) (after u us).2 ok (Nat.le_of_not_gt first)⟩
termination_by xs.length
decreasing_by subst_vars;simp;omega

theorem canonical {s : Site} {xs l r : List Nat} {i : Nat} (ok : Slice xs 0 i s l r) :
    Slice xs 0 i s (xs.take s.start) (xs.drop (s.start+s.more+1)) := by
  have pos : s.start = l.length := by have := ok.beginAt;omega
  have left : xs.take s.start = l := by
    rw [ok.data,List.append_assoc,pos,List.take_left]
  have right : xs.drop (s.start+s.more+1) = r := by
    rw [ok.data,List.drop_left' (by rw [List.length_append,List.length_replicate,pos];omega)]
  rw [left,right];exact ok

theorem recover {xs : List Nat} {i : Nat} {s : Site} (hit : (table xs)[i]? = some s) :
    Slice xs 0 i s (xs.take s.start) (xs.drop (s.start+s.more+1)) := by
  rw [table,List.getElem?_toArray] at hit
  obtain ⟨a,b,ok⟩ := identifies _ _ _ _ hit
  exact canonical ok

end RCompress.Deflate.Describe.Pulse.Flank

namespace RCompress.Deflate.Describe.Pulse.Flank

theorem complete {xs : List Nat} {i : Nat} (inside : i < xs.length) :
    ∃ s, (table xs)[i]? = some s ∧
      Slice xs 0 i s (xs.take s.start) (xs.drop (s.start+s.more+1)) := by
  have le : i < (table xs).size := by rw [space];exact inside
  have hit := Array.getElem?_eq_getElem le
  exact ⟨_,hit,recover hit⟩

theorem observed {xs a z : List Nat} {s : Site} {i : Nat} (h : Slice xs 0 i s a z) :
    xs[i]? = some s.width := by
  have less : s.offset < (List.replicate (s.more+1) s.width).length := by
    rw [List.length_replicate];have := h.inside;omega
  rw [h.data,List.append_assoc,h.locate,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_append_left less,List.getElem?_replicate,
    ite_eq_left (Nat.lt_succ_of_le h.inside)]

theorem extent {xs a z : List Nat} {s : Site} {i : Nat} (h : Slice xs 0 i s a z) :
    s.start + s.offset = i ∧ s.start + s.more < xs.length := by
  obtain ⟨eq,start,inside,_,_,_⟩ := h
  rw [eq,List.length_append,List.length_append,List.length_replicate];omega

end RCompress.Deflate.Describe.Pulse.Flank
