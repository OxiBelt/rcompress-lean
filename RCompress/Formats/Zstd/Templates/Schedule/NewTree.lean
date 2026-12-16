import RCompress.Formats.Zstd.Templates.Schedule.ActivationCost

namespace RCompress.Zstd.Templates.Schedule
open Huffman

def active (j : Job) := if j.reuse < j.plain then j.allowed else []
def extra (j : Job) := j.plain-j.reuse

theorem active_iff {j : Job} {a : Origin} :
    a ∈ active j ↔ j.reuse < j.plain ∧ a ∈ j.allowed := by
  unfold active;split <;> simp [*]

def extend (f : Profile) (j : Job) (n : Nat) (a : Origin) : Ticket :=
  let prior := f.best (some a)
  ⟨prior.saved+extra j,⟨n,a⟩::prior.marks⟩

def buy (f : Profile) (j : Job) (n : Nat) (a : Origin) : Ticket :=
  let proposed := extend f j n a
  if charge none a ≤ proposed.saved then
    {proposed with saved := proposed.saved-charge none a}
  else f.common

variable {js : List Job} {j : Job} {s : State} {a : Origin} {f : Profile}

theorem hold {t : Ticket} (h : t.sound s js) (j : Job) : t.sound s (j::js) := by
  obtain ⟨n,run,limit⟩ := h
  exact ⟨_,.keep run,by simp only [baseline,List.map_cons,List.sum_cons] at *;omega⟩

theorem extend_ok (h : Exact f js) (on : a ∈ active j) :
    (extend f j js.length a).sound (some a) (j::js) := by
  obtain ⟨cheap,live⟩ := active_iff.mp on
  obtain ⟨n,tail,le⟩ := h.sound (some a)
  refine ⟨_,.use live tail,?_⟩
  simp only [extend,extra,charge,↓reduceIte,baseline,List.map_cons,List.sum_cons] at le ⊢
  omega

theorem buy_ok (h : Exact f js) (on : a ∈ active j) (state : State) :
    (buy f j js.length a).sound state (j::js) := by
  obtain ⟨k,path,le⟩ := extend_ok h on
  obtain ⟨p,install,cost⟩ := move path state
  rw [buy]
  split
  next affordable =>
    refine ⟨_,install,?_⟩
    have price : credit (some a) = charge none a := by simp [credit,charge]
    simp only
    omega
  next => exact hold (h.common _) _

end RCompress.Zstd.Templates.Schedule
