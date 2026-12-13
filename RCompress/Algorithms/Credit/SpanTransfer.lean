import RCompress.Algorithms.Credit.SpanValid

namespace RCompress.LZ.Credit

variable {p q : Limits} {h g x : Bytes} {ts : List Token} {t : Token}

theorem shrink {w k : Nat} (le : w ≤ k) (h : Bytes) :
    retain w (retain k h) = retain w h := by
  rw [retain,retain_length,retain,List.drop_drop,retain]
  congr 1;omega

theorem suffix (h x : Bytes) (n : Nat) :
    retain n (h++x) = retain (n-x.length) h ++ retain n x := by
  rw [retain,List.length_append,List.drop_append,List.drop_eq_drop_min (l := h),
    show min (h.length+x.length-n) h.length = h.length-(n-x.length) by omega,
    show h.length+x.length-n-h.length = x.length-n by omega]
  rfl

theorem sameSuffix {n k : Nat} (agree : retain k h = retain k g) (le : n ≤ k) :
    retain n h = retain n g := by rw [← shrink le h,agree,shrink le]

theorem replaceStep (s : Step p h t x) (kind : Inside q.minLength q.maxLength t)
    (room : (single t).reach ≤ q.window)
    (suffix : retain (single t).seed h = retain (single t).seed g) : Step q g t x := by
  cases t with
  | lit => exact s
  | copy d n =>
    have hit := (copy_retain (Nat.le_refl d)).mpr s.2.2
    change retain d h = retain d g at suffix
    rw [suffix] at hit
    exact ⟨⟨room,kind.2⟩,s.2.1,(copy_retain (Nat.le_refl d)).mp hit⟩

theorem transfer (valid : Expands p h ts x)
    (kinds : ∀ t ∈ ts, Inside q.minLength q.maxLength t)
    (room : (bill ts).reach ≤ q.window)
    (agree : retain (bill ts).seed h = retain (bill ts).seed g) :
    Expands q g ts x := by
  induction valid generalizing g with
  | nil => exact .nil _
  | @cons h t ts a y step later ih =>
    simp only [cons,thenDo,size] at room agree
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp kinds
    refine .cons (replaceStep step head (Nat.le_trans (Nat.le_max_left ..) room)
      (sameSuffix agree (Nat.le_max_left ..))) (ih rest
        (Nat.le_trans (Nat.le_max_right ..) room) ?_)
    rw [suffix,suffix,step.size,sameSuffix agree (Nat.le_max_right ..)]

theorem renew (valid : Expands p h ts x) (q : Limits)
    (lo : q.minLength = p.minLength) (hi : q.maxLength = p.maxLength)
    (reach : (bill ts).reach ≤ q.window)
    (agree : retain (bill ts).seed h = retain (bill ts).seed g) : Expands q g ts x := by
  have ok := (possible.mp ⟨_,valid⟩).1
  exact transfer valid (by rwa [lo,hi]) reach agree

end RCompress.LZ.Credit
