import RCompress.Formats.Brotli.Resume.Finish

namespace RCompress.Brotli.Resume
open Wire

def Stage.buffer : Stage → LZ.Buffer
  | .start .. => #[]
  | .head _ h | .payload _ h .. | .body _ h .. | .done h => h.bytes

theorem Stage.size (s : Stage) : s.buffer.size = s.produced := by cases s <;> rfl

theorem after_buffer (e : Environment) (h : History) (last : Bool) :
    (after e h last).buffer = h.bytes := by cases last <;> rfl

theorem keep_left {α : Type} {xs ys : List α} (left : List α) (h : xs <+: ys) :
    left ++ xs <+: left ++ ys := by
  obtain ⟨r,rfl⟩ := h
  exact ⟨r,List.append_assoc ..⟩

theorem copy_bytes {e : Environment} {h t : History} {v : Reference}
    (step : CopySpec e h v t) : h.bytes.toList <+: t.bytes.toList := by
  cases step with
  | localCopy _ _ _ data => rw [data];exact List.prefix_append ..
  | shared _ _ _ _ _ data =>
    rw [data,List.append_assoc]
    exact List.prefix_append ..
  | transformed => rw [History.put_list];exact List.prefix_append ..

theorem insertion {e : Environment} {a b : History} {op : Instruction}
    (h : Applies e a op b) : a.bytes.toList ++ op.literals <+: b.bytes.toList := by
  rw [← History.put_list]
  unfold Applies at h
  split at h
  next => subst b;exact List.prefix_rfl
  next => exact copy_bytes h

theorem Step.retains {pos : Nat} {s t : Stage} {bits : Bits}
    (h : Step pos s t bits) : s.buffer.toList <+: t.buffer.toList := by
  cases h with
  | init | head | codes => exact List.prefix_rfl
  | empty | skip | close => rw [after_buffer];exact List.prefix_rfl
  | raw =>
    rw [after_buffer,History.put_list]
    exact List.prefix_append ..
  | issue _ _ _ apply _ => exact (List.prefix_append ..).trans (insertion apply)

theorem Run.retains {pos : Nat} {s : Stage} {out : History} {bits : Bits}
    (run : Run pos s out bits) : s.buffer.toList <+: out.bytes.toList := by
  induction run with
  | stop => exact List.prefix_rfl
  | next step _ ih => exact step.retains.trans ih

/-- Two literal requests starting at the same position must agree on
    the already decoded part, regardless of their final contexts. -/
theorem compatible {t c s x y rev count n bs r tail small full}
    (le : count ≤ n)
    (first : (literals t c s x y rev count).run bs = some (small,r))
    (second : (literals t c s x y rev n).run bs = some (full,tail)) :
    small.bytes <+: full.bytes := by
  induction count generalizing n s x y rev bs with
  | zero =>
    cases first
    induction n generalizing s x y rev r with
    | zero => cases second;exact List.prefix_rfl
    | succ n ih =>
      simp only [literals,Grammar.run_bind,Option.bind_eq_some_iff,Prod.exists] at second
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,more⟩ := second
      split at more
      next =>
        have h := ih (by omega) more
        rw [List.reverse_cons] at h
        exact (List.prefix_append ..).trans h
      next => contradiction
  | succ count ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [literals,Grammar.run_bind,Option.bind_eq_some_iff,Prod.exists] at first second
      obtain ⟨k,r,h,a,u,i,b,v,j,d,w,l,more⟩ := first
      rw [h] at second
      obtain ⟨_,_,eq,second⟩ := second
      cases eq
      rw [i] at second
      obtain ⟨_,_,eq,second⟩ := second
      cases eq
      rw [j] at second
      obtain ⟨_,_,eq,second⟩ := second
      cases eq
      rw [l] at second
      obtain ⟨_,_,eq,second⟩ := second
      cases eq
      split at more
      next valid =>
        rw [ite_eq_left valid] at second
        exact ih (Nat.le_of_succ_le_succ le) more second
      next => contradiction

end RCompress.Brotli.Resume
