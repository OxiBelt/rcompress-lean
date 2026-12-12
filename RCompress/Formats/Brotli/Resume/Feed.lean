import RCompress.Formats.Brotli.Resume.Pump

namespace RCompress.Brotli.Resume
open Wire

variable {s t : Stage} {bs rest extra : Bits} {pos k : Nat} {h : History}

theorem read_append (hit : read s bs = some (t,rest)) (extraSize : extra.length%8 = 0) :
    read s (bs ++ extra) = some (t,rest ++ extra) := by
  let pos := 8-bs.length%8
  have initial : (pos+bs.length)%8 = 0 := by unfold pos;omega
  have next : (pos+(bs ++ extra).length)%8 = 0 := by rw [List.length_append];omega
  obtain ⟨a,h,rfl⟩ := (read_iff initial).mp hit
  exact (read_iff next).mpr ⟨a,h,List.append_assoc ..⟩

theorem pump_append (k : Nat) (s : Stage) (bs : Bits) (extraSize : extra.length%8 = 0) :
    pump k s (bs ++ extra) =
      pump k (pump k s bs).stage ((pump k s bs).suffix ++ extra) := by
  cases hit : read s bs with
  | none => rw [pump_none hit]
  | some pair =>
    obtain ⟨t,r⟩ := pair
    by_cases gate : t.demand ≤ k ∧ moves s t bs r
    · have ok : moves s t (bs ++ extra) (r ++ extra) = true := by
        have := moves_iff.mp gate.2
        rw [moves_iff,List.length_append,List.length_append]
        omega
      rw [pump_more hit gate.1 gate.2,pump_more (read_append hit extraSize) gate.1 ok]
      exact pump_append k t r extraSize
    · rw [pump_step hit,ite_eq_right gate]
termination_by (k-s.produced+bs.length,s.rank)
decreasing_by exact shorter hit gate.1 gate.2

theorem Cursor.feed_append (old : Cursor) (limit : Nat) (xs ys : Bytes) :
    old.feed limit (xs ++ ys) = (old.feed limit xs).feed limit ys := by
  rw [feed,unpack_append,← List.append_assoc]
  exact pump_append _ _ _ (by simp : (unpack ys).length%8 = 0)

def Cursor.chunks (old : Cursor) (limit : Nat) (parts : List Bytes) :=
  parts.foldl (fun current bytes => current.feed limit bytes) old

theorem Cursor.splits (old : Cursor) (limit : Nat) (a : Bytes) (parts : List Bytes) :
    (old.feed limit a).chunks limit parts = old.feed limit (a ++ parts.flatten) := by
  induction parts generalizing a with
  | nil => simp [chunks]
  | cons x xs ih =>
    rw [chunks,List.foldl_cons,← chunks,← feed_append,ih,List.flatten_cons,List.append_assoc]

inductive Trace : Nat → Stage → Stage → Bits → Prop where
  | nil {pos : Nat} {s : Stage} : Trace pos s s []
  | next {pos : Nat} {s t last : Stage} {a b : Bits} :
    Step pos s t a → Trace (pos+a.length) t last b → Trace pos s last (a ++ b)

theorem Trace.finish {t : Stage} (trace : Trace pos s t bs) (run : Run (pos+bs.length) t h rest) :
    Run pos s h (bs ++ rest) := by
  induction trace with
  | nil => exact run
  | next step _ ih =>
    rw [List.length_append,← Nat.add_assoc] at run
    rw [List.append_assoc]
    exact .next step (ih run)

theorem pump_path (k : Nat) (s : Stage) (bs : Bits) (pos : Nat)
    (align : (pos+bs.length)%8 = 0) :
    ∃ a, Trace pos s (pump k s bs).stage a ∧ bs = a ++ (pump k s bs).suffix := by
  cases hit : read s bs with
  | none =>
    rw [pump_none hit]
    exact ⟨_,.nil,rfl⟩
  | some p =>
    obtain ⟨t,r⟩ := p
    rw [pump_step hit]
    split
    next gate =>
      obtain ⟨a,step,eq⟩ := (read_iff align).mp hit
      have next : (pos+a.length+r.length)%8 = 0 := by
        rw [eq,List.length_append] at align;omega
      obtain ⟨b,path,tail⟩ := pump_path k t r _ next
      exact ⟨_,.next step path,by rw [List.append_assoc,← tail,← eq]⟩
    next => exact ⟨_,.nil,rfl⟩
termination_by (k-s.produced+bs.length,s.rank)
decreasing_by apply shorter hit <;> solve_by_elim [And.left,And.right]

theorem Run.finished (ok : Run pos s h bs) (budget : h.bytes.size ≤ k) (r : Bits)
    (align : (pos+(bs ++ r).length)%8 = 0) : pump k s (bs ++ r) = ⟨.done h,r⟩ := by
  induction ok with
  | stop => exact pump_none (s := .done _) rfl
  | @next pos s t a out b first later ih =>
    have tail : (pos+a.length+(b ++ r).length)%8 = 0 := by
      rw [List.append_assoc,List.length_append,← Nat.add_assoc] at align
      exact align
    rw [List.append_assoc] at align ⊢
    by_cases progress : moves s t (a ++ (b ++ r)) (b ++ r) = true
    · have read := (read_iff align).mpr ⟨_,first,rfl⟩
      rw [pump_more read (Nat.le_trans later.bound budget) progress]
      exact ih budget tail
    · obtain ⟨rfl,rfl⟩ := self first progress
      exact ih budget tail

theorem finished_iff (safe : s.demand ≤ k) (align : (pos+bs.length)%8 = 0) :
    pump k s bs = ⟨.done h,rest⟩ ↔
    h.bytes.size ≤ k ∧ ∃ a, Run pos s h a ∧ bs = a ++ rest := by
  constructor
  · intro eq
    obtain ⟨a,path,split⟩ := pump_path k s bs pos align
    have limit := (pump_safe k s bs safe).1
    rw [eq] at path split limit
    have done := path.finish (h := h) (rest := []) Run.stop
    rw [List.append_nil] at done
    exact ⟨limit,_,done,split⟩
  · rintro ⟨limit,_,run,rfl⟩
    exact run.finished limit rest align

end RCompress.Brotli.Resume
