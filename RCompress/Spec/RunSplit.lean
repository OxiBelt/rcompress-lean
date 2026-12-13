import RCompress.Cost.RunOptimal
import RCompress.Algorithms.HeaderPieces

namespace RCompress.Brotli.Run
open Deflate.Describe (span span_replicate span_stop)

variable {r s t : Repetition} {w n : Nat} {ops : List Op} {xs : List Nat}

theorem Expands.split (ok : Expands r ops (List.replicate n w ++ xs) t)
    (pos : 0 < n) (boundary : xs.head? ≠ some w) :
    ∃ as bs mid, ops = as ++ bs ∧ Expands r as (List.replicate n w) mid ∧
      Expands mid bs xs t := by
  induction ops generalizing n r with
  | nil =>
    cases n with
    | zero => contradiction
    | succ n => rw [List.replicate_succ,List.cons_append] at ok;cases ok
  | cons a ops ih =>
    generalize h : List.replicate n w ++ xs = input at ok
    cases ok with
    | @cons _ _ _ _ ys valid width tail =>
      let e := a.effect r
      have hi : 0 < e.count := positive ..
      have value : e.width = w := by
        have hd := congrArg List.head? h
        change (List.replicate n w ++ xs).head? = (List.replicate e.count e.width ++ ys).head? at hd
        rw [show n = n-1+1 by omega,show e.count = e.count-1+1 by omega,
          List.replicate_succ,List.replicate_succ] at hd
        simpa using hd.symm
      change _ = List.replicate e.count e.width ++ ys at h
      rw [value] at h
      have bound := congrArg (span w) h
      rw [span_replicate,span_replicate,span_stop boundary] at bound
      have part : n = e.count + (n-e.count) := by omega
      rw [part,← List.replicate_append_replicate,List.append_assoc] at h
      rw [← List.append_cancel_left h] at tail
      have paste {as : List Op} {u : Repetition}
          (more : Expands e.next as (List.replicate (n-e.count) w) u) :
          Expands r (a::as) (List.replicate n w) u := by
        have step := Expands.cons valid width more
        change Expands r (a::as) (List.replicate e.count e.width ++ _) u at step
        rwa [value,List.replicate_append_replicate,← part] at step
      by_cases done : n-e.count = 0
      · refine ⟨[a],ops,_,rfl,paste (by rw [done];exact .nil _),?_⟩
        simpa [done] using tail
      · obtain ⟨as,bs,u,rfl,left,right⟩ := ih tail (by omega)
        exact ⟨a::as,bs,u,rfl,paste left,right⟩

def End (v w : Nat) (s : Repetition) :=
  s.nonzero = anchor v w ∧ (s.tag = 0 ∨ s.tag = tag w)

theorem finish_op {a : Op} (ok : a.Valid) (mem : 0 < r.nonzero)
    (eq : (a.effect r).width = w) : End r.nonzero w (a.effect r).next := by
  by_cases direct : a.symbol < 16
  · simp [Op.effect,extend,direct] at eq
    subst w
    simp [End,Op.effect,extend,direct,anchor]
  · have hi := ok.1
    rcases (show a.symbol = 16 ∨ a.symbol = 17 by omega) with e|e <;>
      simp [Op.effect,extend,e] at eq <;> subst w <;>
      simp [End,Op.effect,extend,e,anchor,tag,Nat.ne_of_gt mem]

theorem End.positive (done : End r.nonzero w s) (mem : 0 < r.nonzero) :
    0 < s.nonzero := by rw [done.1,anchor];split <;> omega

theorem End.change (done : End r.nonzero w s) {v : Nat} (new : v ≠ w) :
    fresh s v := by
  obtain ⟨val,tagged⟩ := done
  unfold fresh
  unfold tag at tagged
  unfold anchor at val
  split at tagged <;> split at val <;> omega

theorem nil_only (run : Expands s ops [] t) : s = t := by
  generalize h : ([] : List Nat) = input at run
  cases run with
  | nil => rfl
  | @cons _ _ a _ _ _ _ _ =>
    have size := congrArg List.length h
    rw [List.length_nil,List.length_append,List.length_replicate] at size
    have pos : 0 < (a.effect s).count := positive ..
    omega

theorem finishes (ok : Expands r ops (List.replicate n w) t)
    (pos : 0 < n) (mem : 0 < r.nonzero) : End r.nonzero w t := by
  induction ops generalizing n r with
  | nil => cases n with
    | zero => omega
    | succ n => rw [List.replicate_succ] at ok;cases ok
  | cons a tail ih =>
    generalize h : List.replicate n w = input at ok
    cases ok with
    | @cons _ _ _ _ ys valid width follow =>
      have hi : 0 < (a.effect r).count := positive ..
      have val : (a.effect r).width = w := by
        apply List.eq_of_mem_replicate (n := n)
        rw [h]
        exact List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega,rfl⟩)
      have step := finish_op valid mem val
      have size := congrArg List.length h
      rw [List.length_append,List.length_replicate,List.length_replicate] at size
      rw [val,size,← List.replicate_append_replicate] at h
      rw [← List.append_cancel_left h] at follow
      by_cases empty : ys.length = 0
      · rw [empty,List.replicate_zero] at follow
        rw [← nil_only follow];exact step
      · obtain ⟨last,other⟩ := ih follow (by omega) (step.positive mem)
        rw [step.1] at last
        refine ⟨?_,other⟩
        simp only [anchor] at last ⊢
        split at last <;> split <;> omega

end RCompress.Brotli.Run
