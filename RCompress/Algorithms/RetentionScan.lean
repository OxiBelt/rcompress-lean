import RCompress.Algorithms.RetentionBudget

namespace RCompress.Retention.Cut
variable {S V : Type}

structure Cell (S V : Type) where
  row : Stage S V
  floor : Nat

/-- Each cell advertises a lower bound on every query strictly after it. -/
def Sound : List (Cell S V) → Prop
  | [] => True
  | r::rs => (∀ s, r.floor ≤ (ask (rs.map Cell.row) s).cost) ∧ Sound rs

structure Reply (S V : Type) where
  value : Option (Quote S V)
  visits : Nat

def scan : List (Cell S V) → S → Ceiling → Reply S V
  | [],_,_ => ⟨some ⟨0,0,[]⟩,0⟩
  | r::rs,s,c =>
    let offer := r.row.best
    let limit := cap c offer
    let pay := (r.row.hold s).fee
    let backup := offer.bind (trim c)
    if allowed limit (pay + r.floor) then
      let more := scan rs s (rest limit pay)
      ⟨match more.value with
       | some q => some (q.stay pay)
       | none => backup,more.visits+1⟩
    else ⟨backup,1⟩

theorem exact {rs : List (Cell S V)} (ok : Sound rs) (s : S) (c : Ceiling) :
    (scan rs s c).value = trim c (ask (rs.map Cell.row) s) := by
  induction rs generalizing c with
  | nil => cases c <;> simp [scan,ask,trim,allowed]
  | cons r rs ih =>
    rw [Sound] at ok
    rw [List.map_cons,ask,takeHold,scan]
    dsimp only [Quote.stay]
    split
    next pass =>
      have first := smaller (Nat.le_add_right ..) pass
      rw [ih ok.2,trim]
      simp only [tail first]
      by_cases hit : allowed (cap c r.row.best)
          ((r.row.hold s).fee + (ask (rs.map Cell.row) s).cost) = true
      · simp [hit]
      · simp [hit]
    next stop =>
      have low := ok.1 s
      have bad : ¬allowed (cap c r.row.best)
          ((r.row.hold s).fee + (ask (rs.map Cell.row) s).cost) = true :=
        fun good => stop (smaller (Nat.add_le_add_left low _) good)
      simp [bad]

theorem visits_le (rs : List (Cell S V)) (s : S) (c : Ceiling) :
    (scan rs s c).visits ≤ rs.length := by
  induction rs generalizing c with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    rw [scan,List.length_cons]
    split
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.le_add_left _ _

end RCompress.Retention.Cut
