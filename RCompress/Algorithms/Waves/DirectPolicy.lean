import RCompress.Algorithms.Waves.TokenJump
import RCompress.Algorithms.Waves.ShortcutPlan
import RCompress.Algorithms.Waves.QuotientPrices

namespace RCompress.LZ.Wave.Direct.Period
open Rebase

variable {p : Limits} {h v : Bytes} {ts : List Token} {w cap b allowed : Nat}

theorem decision (valid : Expands p h ts v) (wide : 0 < w) :
    Within ts [mode w] (fun _ => 1) b cap ↔
      required ts ≤ cap ∧ cost w cap ts ≤ b := by
  have live := Direct.live (Shortcut.accurate cap valid) wide
  obtain ⟨ok,len,_⟩ := optimal live
  rw [result valid wide]
  constructor
  · rintro ⟨xs,prog,steps,hit,limit⟩
    rw [Uniform.unit] at limit
    exact ⟨prog.required_le,Nat.le_trans (lower (prog.keeps hit)) limit⟩
  · rintro ⟨room,bound⟩
    exact ⟨_,maximal valid room,_,ok,by rw [Uniform.unit,len];exact bound⟩

theorem cheapest (valid : Expands p h ts v) (wide : 0 < w)
    {xs : List Op} {tasks : List Task} (member : Program cap ts xs)
    (yes : Schedule [mode w] xs tasks) : cost w cap ts ≤ tasks.length := by
  rw [result valid wide]
  exact lower (member.keeps yes)

theorem falls (valid : Expands p h ts v) (wide : 0 < w)
    {x y : Nat} (le : x ≤ y) : cost w y ts ≤ cost w x ts := by
  have ok := Direct.live (Shortcut.accurate x valid) wide
  obtain ⟨plan,eq,_⟩ := optimal ok
  rw [result valid wide,result valid wide (cap := x),← eq]
  exact lower (Shortcut.monotone le plan)

def test (ts : List Token) (w budget cap : Nat) :=
  decide (required ts ≤ cap ∧ cost w cap ts ≤ budget)

def query (ts : List Token) (w budget allowed : Nat) :=
  let hi := min allowed (Bounds.ceilingFor w ts)
  let score := Search.jump (test ts w budget) (fun i => Bounds.band w i (hi+1) ts)
    (required ts) (hi+1)
  (if score.1 ≤ hi then some score.1 else none,score.2)

theorem widest (w : Nat) : Local.widest [mode w] = w := by simp [Local.widest,mode]

theorem query_eq (valid : Expands p h ts v) (wide : 0 < w) (b allowed : Nat) :
    query ts w b allowed = Policy.query ts [mode w] (fun _ => 1) b allowed := by
  have eq : test ts w b = affordable ts [mode w] (fun _ => 1) b := by
    funext i
    rw [Bool.eq_iff_iff,test,decide_eq_true_eq,affordable_iff valid,decision valid wide]
  simp only [query,Policy.query,Policy.limit,select,widest,eq]

theorem probes (valid : Expands p h ts v) (wide : 0 < w) (b allowed : Nat) :
    (query ts w b allowed).2 ≤ w.log2+1 := by
  rw [query_eq valid wide]
  apply Policy.probes
  rw [widest,Nat.max_eq_left wide]
  exact (Nat.log2_lt (Nat.ne_of_gt wide)).mp (Nat.lt_succ_self _)

theorem answer (valid : Expands p h ts v) (wide : 0 < w) (b allowed : Nat) :
    match (query ts w b allowed).1 with
    | none => ¬ Within ts [mode w] (fun _ => 1) b allowed
    | some c => Policy.Minimum ts [mode w] (fun _ => 1) b allowed c := by
  rw [query_eq valid wide]
  exact Policy.result valid _ _ _ _

end RCompress.LZ.Wave.Direct.Period
