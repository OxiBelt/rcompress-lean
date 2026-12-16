import RCompress.Formats.Zstd.Templates.Schedule.Robust.RealizedMaximum
import RCompress.Formats.Zstd.Templates.Schedule.HorizonFrontier

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

abbrev Outcome := State × Nat

def outcomes (s : State) : List Job → List Outcome
  | [] => [(s,0)]
  | j::js =>
    (outcomes s js).map (fun (e,k) => (e,j.plain+k)) ++
    j.allowed.flatMap (fun a => (outcomes (some a) js).map
      (fun (e,k) => (e,j.reuse+charge s a+k)))

variable {s t : State} {js : List Job} {ms : List Mark} {n r : Nat}

theorem enumerate : (t,n) ∈ outcomes s js ↔
    ∃ marks, Route s js marks n ∧ exitState s marks = t := by
  induction js generalizing s n with
  | nil =>
    constructor
    · intro h
      obtain ⟨rfl,rfl⟩ : t = s ∧ n = 0 := by simpa [outcomes] using h
      exact ⟨_,.nil _,rfl⟩
    · rintro ⟨ms,path,rfl⟩
      cases path
      exact List.mem_cons_self
  | cons j js ih =>
    rw [outcomes,List.mem_append]
    constructor
    · rintro (plain|coded)
      · obtain ⟨⟨e,k⟩,hit,eq⟩ := List.mem_map.mp plain
        cases eq
        obtain ⟨_,run,last⟩ := ih.mp hit
        exact ⟨_,.keep run,last⟩
      · obtain ⟨a,key,next⟩ := List.mem_flatMap.mp coded
        obtain ⟨⟨e,k⟩,hit,eq⟩ := List.mem_map.mp next
        cases eq
        obtain ⟨_,run,last⟩ := ih.mp hit
        exact ⟨_,.use key run,last⟩
    · rintro ⟨_,run,last⟩
      cases run with
      | keep tail => exact .inl (List.mem_map.mpr ⟨_,ih.mpr ⟨_,tail,last⟩,rfl⟩)
      | @use _ _ _ _ _ a key tail =>
        exact .inr (List.mem_flatMap.mpr ⟨a,key,List.mem_map.mpr ⟨_,ih.mpr ⟨_,tail,last⟩,rfl⟩⟩)

def difference (a b : Outcome) := a.2+due a.1 b.1-b.2

def regret (choices : List Outcome) (a : Outcome) :=
  (choices.map (difference a)).foldl max 0

def exhaustive (s : State) (js : List Job) :=
  let choices := outcomes s js
  (choices.map (regret choices)).min?

theorem pairs (a : Outcome) (choices : List Outcome) :
    regret choices a ≤ r ↔ ∀ b ∈ choices, difference a b ≤ r := by
  rw [regret,peakTest]
  constructor
  · exact fun h b hit => h.2 _ (List.mem_map_of_mem hit)
  · intro all
    refine ⟨Nat.zero_le _,?_⟩
    intro k mem
    obtain ⟨b,h,rfl⟩ := List.mem_map.mp mem
    exact all b h

theorem pairwise :
    regret (outcomes s js) (exitState s ms,n) ≤ r ↔ Within s js ms n r := by
  rw [pairs]
  constructor
  · intro bound ks
    obtain ⟨other,m,path,eq,_⟩ := splitBest s js ks
    have x := bound _ (enumerate.mpr ⟨_,path,rfl⟩)
    have y := transferValue (exitState s ms) (exitState s other) ks
    simp only [difference] at x
    omega
  · rintro h ⟨e,k⟩ hit
    obtain ⟨_,path,eq⟩ := enumerate.mp hit
    have left := h [gate e]
    have right := candidate path [gate e]
    rw [one] at left
    rw [eq,one,self] at right
    simp only [difference]
    omega

theorem matchesRisk (s : State) (js : List Job) :
    exhaustive s js = some (decideBatch s js).risk := by
  let q := decideBatch s js
  have sol := minimax s js
  change Minimax s js q.marks q.cost q.risk at sol
  have eq : regret (outcomes s js) (exitState s q.marks,q.cost) = q.risk := by
    exact Nat.le_antisymm (pairwise.mpr sol.2.1)
      (sol.2.2 _ _ _ sol.1 (pairwise.mp (Nat.le_refl _)))
  apply List.min?_eq_some_iff.mpr
  refine ⟨List.mem_map.mpr ⟨_,enumerate.mpr ⟨_,sol.1,rfl⟩,eq⟩,?_⟩
  intro k hit
  obtain ⟨⟨a,n⟩,key,rfl⟩ := List.mem_map.mp hit
  obtain ⟨_,path,rfl⟩ := enumerate.mp key
  exact sol.2.2 _ _ _ path (pairwise.mp (Nat.le_refl _))

end Robust

end RCompress.Zstd.Templates.Schedule
