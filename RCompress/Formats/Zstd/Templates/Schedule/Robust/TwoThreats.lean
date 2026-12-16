import RCompress.Formats.Zstd.Templates.Schedule.Robust.RegretFormula

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

def states : List State := none :: (List.finRange 241).map some
def peak (score : State → Nat) := states.maxOn score (by simp [states])
def except (score : State → Nat) (u : State) (t : State) :=
  if t = u then 0 else score t
def second (score : State → Nat) (u : State) :=
  let g := except score u
  g (peak g)

theorem entry (t : State) : t ∈ states := by
  cases t <;> simp [states,List.mem_finRange]

theorem high (score : State → Nat) (t : State) : score t ≤ score (peak score) :=
  List.le_apply_maxOn_of_mem (f := score) (entry t)

theorem second_iff {f : State → Nat} {u : State} {r : Nat} :
    second f u ≤ r ↔ ∀ t, u ≠ t → f t ≤ r := by
  constructor
  · intro cap t ne
    have h := high (except f u) t
    rw [except,ite_eq_right (Ne.symm ne)] at h
    exact Nat.le_trans h cap
  · intro upper
    change except f u (peak (except f u)) ≤ r
    rw [except]
    split
    · exact Nat.zero_le _
    next ne => exact upper _ (Ne.symm ne)

theorem second_le (f : State → Nat) (u : State) :
    second f u ≤ f (peak f) := second_iff.mpr (fun t _ => high f t)

theorem risk_iff {s : State} {ms : List Mark} {js : List Job} {n r : Nat} :
    Within s js ms n r ↔ n+second (benefit s js) (exitState s ms) ≤ value s js+r := by
  rw [← estimate_iff]
  constructor
  · rintro ⟨le,cap⟩
    have lo : second (benefit s js) (exitState s ms) ≤ value s js+r-n := by
      exact second_iff.mpr (fun t ne => by have := cap t ne; omega)
    omega
  · intro h
    refine ⟨by omega,?_⟩
    intro t ne
    have low := second_iff.mp (Nat.le_refl (second (benefit s js) (exitState s ms))) t ne
    omega

end Robust

end RCompress.Zstd.Templates.Schedule
