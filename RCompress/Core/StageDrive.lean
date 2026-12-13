import RCompress.Core.StagePulse

namespace RCompress.Wire.Script

variable {ι α : Type} {R : ι → Type} {n k p : Nat} {g : Grammar α} {s : Script R α}
  {f : Reader α} {t : Trial R α}

structure Valid (n k p : Nat) (f : Reader α) (t : Trial R α) : Prop where
  counts : Counts n k p t.stats
  future : Tracks n k f t
  now : t.result = f []

theorem Valid.feed (ok : Valid n k p f t) (bs : Bits) :
    Valid n k (p+1) (fun more => f (bs++more)) (t.add n bs) := by
  obtain ⟨event,a⟩ := t
  obtain ⟨counts,future,_⟩ := ok
  cases event with
  | invalid => exact ⟨counts.more,fun _ => future _,(future _).symm⟩
  | finish x r =>
    refine ⟨counts.more,fun more => ?_,?_⟩
    · change f _ = some (x,(r++bs)++more)
      rw [List.append_assoc];exact future _
    · rw [List.append_nil];exact (future bs).symm
  | pause s prev =>
    obtain ⟨safe,_,eq⟩ := future
    obtain ⟨num,tracks,result⟩ := correct safe counts (prev++bs)
    have ext : (fun more => f (bs++more)) = fun more => s.sequence.run (prev++bs++more) := by
      funext more;rw [eq,List.append_assoc]
    rw [ext];exact ⟨num,tracks,by rw [List.append_nil];exact result⟩

theorem Valid.many (ok : Valid n k p f t) (parts : List Bits) :
    Valid n k (p+parts.length) (fun more => f (parts.flatten++more))
      (parts.foldl (Trial.add n) t) := by
  induction parts generalizing t f p with
  | nil => exact ok
  | cons x xs ih =>
    rw [List.length_cons,List.flatten_cons,List.foldl_cons]
    have step := ih (ok.feed x)
    rw [show p+1+xs.length = p+(xs.length+1) by omega] at step
    simpa only [List.append_assoc] using step

theorem Models.start (ok : Models n k s g) (bs : Bits) :
    Valid n k 1 (fun more => g.run (bs++more)) (scan n s bs {}) := by
  have zero : Counts n k 0 {} := ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  obtain ⟨a,b,c⟩ := correct (k := k) (a := {}) ok.safe zero bs
  have eq := funext ok.exact
  rw [eq] at b c
  exact ⟨a,b,by rw [List.append_nil];exact c⟩

theorem Models.drive (ok : Models n k s g) (parts : List Bits) :
    Valid n k (max 1 parts.length) (fun more => g.run (parts.flatten++more))
      (Script.drive n s parts) := by
  cases parts with
  | nil => exact ok.start []
  | cons x xs =>
    have all := (ok.start x).many xs
    rw [Script.drive,List.length_cons,List.flatten_cons,
      show max 1 (xs.length+1) = 1+xs.length by omega]
    simpa only [List.append_assoc] using all

theorem Models.refines (ok : Models n k s g) (parts : List Bits) :
    (Script.drive n s parts).result = g.run parts.flatten := by
  simpa using (ok.drive parts).now

theorem Valid.calls (ok : Valid n k p f t) :
    t.stats.successes + t.stats.misses ≤ k+p ∧
      t.stats.saved ≤ (n-1)*p ∧ t.stats.peak ≤ n-1 :=
  ⟨Nat.add_le_add ok.counts.success ok.counts.failure,
    Nat.le_trans ok.counts.retained (Nat.mul_le_mul_left _ ok.counts.failure),ok.counts.maximum⟩

end RCompress.Wire.Script
