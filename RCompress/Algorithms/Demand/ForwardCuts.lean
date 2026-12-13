import RCompress.Algorithms.Demand.GroupRun

namespace RCompress.LZ.Demand

theorem descending (b : Nat) (s : Set) :
    (carve b s).2.Pairwise (fun a b => b < a) := by
  rw [carve]
  split
  next => exact .nil
  next k hit =>
    split
    next =>
      refine List.pairwise_cons.mpr ⟨?_,descending b (s.erase k)⟩
      intro i m
      have mem := ((partition _ _ i).2.mp m).1
      obtain ⟨ne,old⟩ := Std.TreeSet.mem_erase.mp mem
      have := (maximum hit).2 _ old
      have diff : k ≠ i := fun e => ne (Nat.compare_eq_eq.mpr e)
      omega
    next => exact .nil
termination_by s.size
decreasing_by apply smaller;apply (maximum (by assumption)).1

theorem ascending (b : Nat) (s : Set) :
    (carve b s).2.reverse.Pairwise (· < ·) :=
  List.pairwise_reverse.mpr (descending b s)

def source (b : Nat) (t : Token) :=
  match t with
  | .lit _ => b
  | .copy d _ => b-d

def Room (p : Limits) := 2*p.maxLength ≤ p.window+1

variable {p : Limits} {h x : Bytes} {t : Token} {cap i j k : Nat}

theorem safeEarlier (step : Step p h t x) (room : Room p)
    (past : h.length < i) (order : i < j) (fit : j ≤ h.length+x.length)
    (mem : k ∈ (atPos h.length t j).needs cap) (live : k ≠ source h.length t) :
    i ≤ k+p.window := by
  have all := Query.sub _ _ mem
  unfold Room at room
  cases t with
  | lit =>
    have := step.size
    simp [Token.size] at this;omega
  | copy d n =>
    have bound : d ≤ p.window := step.1.1
    have high : n ≤ p.maxLength := step.1.2.2.2
    have a : d ≤ h.length := step.2.2.2.1
    have b : x.length = n := step.2.1
    simp only [atPos,Query.sources,List.mem_cons,List.not_mem_nil,or_false] at all
    simp only [source] at live
    by_cases beyond : j-h.length < d
    · rw [Nat.mod_eq_of_lt beyond] at all;omega
    · omega

end RCompress.LZ.Demand
