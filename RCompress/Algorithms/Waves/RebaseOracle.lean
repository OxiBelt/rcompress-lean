import RCompress.Algorithms.Waves.RebaseOptimum

namespace RCompress.LZ.Wave.Rebase

/-- Enumerate operand choices independently, before any mode selection. -/
def fill (cap d i : Nat) : Nat → List (List Op)
  | 0 => [[]]
  | n+1 =>
    let tails := fill cap d (i+1) n
    (choices cap d i).flatMap fun x => tails.map (x::·)

def words (cap : Nat) : Token → List (List Op)
  | .lit b => [[.byte b]]
  | .copy d n => if 0 < d ∧ 0 < n then fill cap d 0 n else []

def all (cap : Nat) : List Token → List (List Op)
  | [] => [[]]
  | t::ts =>
    let tails := all cap ts
    (words cap t).flatMap fun w => tails.map (w++·)

variable {i n cap d : Nat} {xs : List Op} {ts : List Token} {t : Token}

theorem fill_iff (pos : 0 < d) : xs ∈ fill cap d i n ↔
    xs.length = n ∧ ∀ j x, xs[j]? = some x → CopyAt cap d (i+j) x := by
  induction n generalizing i xs with
  | zero =>
    constructor
    · intro h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨rfl,by simp⟩
    · rintro ⟨h,_⟩
      obtain rfl := List.length_eq_zero_iff.mp h
      exact List.mem_singleton.mpr rfl
  | succ n ih =>
    rw [fill,List.mem_flatMap]
    constructor
    · rintro ⟨x,hit,mem⟩
      obtain ⟨tail,live,rfl⟩ := List.mem_map.mp mem
      obtain ⟨len,valid⟩ := ih.mp live
      refine ⟨by rw [List.length_cons,len],?_⟩
      rintro (_|j) y got
      · have eq : x = y := Option.some.inj got
        exact eq ▸ (choices_iff pos).mp hit
      · rw [show i+(j+1) = i+1+j by omega]
        exact valid j y got
    · rintro ⟨len,ok⟩
      cases xs with
      | nil => contradiction
      | cons y tail =>
        refine ⟨y,(choices_iff pos).mpr (ok 0 _ rfl),List.mem_map.mpr ⟨tail,ih.mpr ?_,rfl⟩⟩
        refine ⟨Nat.succ.inj len,?_⟩
        intro j x got
        rw [show i+1+j = i+(j+1) by omega]
        exact ok (j+1) x got

theorem words_iff : xs ∈ words cap t ↔ Word cap t xs := by
  cases t with
  | lit b => exact List.mem_singleton
  | copy d n =>
    rw [words,Word]
    split
    next h => simp only [fill_iff h.1,Nat.zero_add,h.1,h.2,true_and]
    next h =>
      constructor
      · intro mem;contradiction
      · rintro ⟨a,b,_⟩;exact (h ⟨a,b⟩).elim

theorem all_iff : xs ∈ all cap ts ↔ Program cap ts xs := by
  induction ts generalizing xs with
  | nil =>
    constructor
    · intro hit
      obtain rfl := List.mem_singleton.mp hit
      exact .nil
    · intro ok;cases ok;exact List.mem_singleton.mpr rfl
  | cons t ts ih =>
    rw [all,List.mem_flatMap]
    constructor
    · rintro ⟨w,mem,rest⟩
      obtain ⟨tail,hit,rfl⟩ := List.mem_map.mp rest
      exact .cons (words_iff.mp mem) (ih.mp hit)
    · intro ok
      cases ok with
      | cons word rest =>
        exact ⟨_,words_iff.mpr word,List.mem_map.mpr ⟨_,ih.mpr rest,rfl⟩⟩

end RCompress.LZ.Wave.Rebase

namespace RCompress.LZ.Wave.Rebase

def routes (cap : Nat) (ts : List Token) (menu : List Mode) :=
  (all cap ts).flatMap (allPlans menu)

def optimum (cap : Nat) (ts : List Token) (menu : List Mode) (f : Fee) :=
  best f (routes cap ts menu)

variable {cap : Nat} {ts : List Token} {menu : List Mode} {tasks : List Task}

theorem routes_iff : tasks ∈ routes cap ts menu ↔
    ∃ ys, Program cap ts ys ∧ Schedule menu ys tasks := by
  simp only [routes,List.mem_flatMap,all_iff,plans]

theorem reduced {p : Limits} {h out : Bytes} (valid : Expands p h ts out) :
    tasks ∈ routes cap ts menu ↔
    required ts ≤ cap ∧ tasks ∈ allPlans menu (Shortcut.program cap ts) := by
  rw [routes_iff,union valid,plans]

theorem optimum_spec (cap : Nat) (ts : List Token) (menu : List Mode) (f : Fee) :
    match optimum cap ts menu f with
    | none => ∀ xs, Program cap ts xs → ∀ plan, ¬ Schedule menu xs plan
    | some plan =>
      (∃ xs, Program cap ts xs ∧ Schedule menu xs plan) ∧
      ∀ xs, Program cap ts xs → ∀ other, Schedule menu xs other → bill f plan ≤ bill f other := by
  by_cases h : routes cap ts menu = []
  · simp only [optimum,best,h,dite_true]
    intro xs ok plan valid
    have hit := routes_iff.mpr ⟨xs,ok,valid⟩
    rw [h] at hit;contradiction
  · obtain ⟨plan,eq,hit,le⟩ := minimum (f := f) h
    rw [optimum,eq]
    exact ⟨routes_iff.mp hit,fun xs ok other valid => le other (routes_iff.mpr ⟨_,ok,valid⟩)⟩

def near : List Op := [.back 1,.back 1,.back 3,.back 1]
def far : List Op := [.back 1,.back 1,.back 3,.back 2]

/-- Changing one lane to an earlier legal source can lose a wave.
    The family reduction requires the maximal rule at all lanes. -/
theorem reversal :
    Program 3 [.copy 1 4] near ∧ Program 3 [.copy 1 4] far ∧
    execute [65] near = some [65,65,65,65] ∧ execute [65] far = execute [65] near ∧
    Schedule [⟨4,1⟩] near [⟨⟨4,1⟩,4⟩] ∧ ¬ Schedule [⟨4,1⟩] far [⟨⟨4,1⟩,4⟩] := by
  refine ⟨all_iff.mp (List.mem_iff_getElem?.mpr ⟨6,by decide +kernel⟩),
    all_iff.mp (List.mem_iff_getElem?.mpr ⟨7,by decide +kernel⟩),?_,?_,plans.mp ?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [← plans];decide +kernel

end RCompress.LZ.Wave.Rebase
