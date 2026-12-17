import RCompress.Algorithms.Checkpoint.Variable.SurveyThreshold

namespace RCompress.LZ.Checkpoint.Variable
open Credit

variable {p : Limits} {ts : List Token} {k d : Nat} {h : Bytes}

theorem consequence (good : decideAll p k ts = .allow d) :
    Supported p ts ∧ (Credit.bill ts).size ≤ k ∧ d = (Credit.bill ts).seed := by
  have granted : (decideAll p k ts).reply (List.replicate d (0 : UInt8)).length = none := by
    simp [good,Decision.reply]
  obtain ⟨valid,seed,room⟩ := success.mp granted
  rw [List.length_replicate] at seed
  have minimal := (success (h := List.replicate (Credit.bill ts).seed (0 : UInt8))).mpr
    ⟨valid,by simp,room⟩
  rw [good,Decision.reply,List.length_replicate] at minimal
  exact ⟨valid,room,Nat.le_antisymm (by split at minimal <;> simp_all) seed⟩

theorem allowIff : decideAll p k ts = .allow d ↔
    Supported p ts ∧ (Credit.bill ts).size ≤ k ∧ d = (Credit.bill ts).seed := by
  refine ⟨consequence,?_⟩
  rintro ⟨valid,room,rfl⟩
  have possible := (success (h := List.replicate (Credit.bill ts).seed 0)).mpr
    ⟨valid,by simp,room⟩
  cases hit : decideAll p k ts with
  | reject => simp [hit,Decision.reply] at possible
  | credit n =>
    rw [hit,Decision.reply] at possible
    split at possible <;> contradiction
  | allow n => rw [(consequence hit).2.2]

theorem enjoy (good : decideAll p k ts = .allow d) (low : d ≤ h.length) :
    ∃ x, Expands p h ts x ∧ x.length ≤ k := by
  obtain ⟨valid,budget,eq⟩ := consequence good
  obtain ⟨x,ok⟩ := canRun valid (by rwa [← eq] : (Credit.bill ts).seed ≤ h.length)
  exact ⟨_,ok,by rwa [← Credit.count ok]⟩

end RCompress.LZ.Checkpoint.Variable
