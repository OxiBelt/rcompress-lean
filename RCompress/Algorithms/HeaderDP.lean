import RCompress.Formats.Deflate.Widths

/-!
Minimize the bits spent describing a given vector of Huffman widths.
A previous width is precisely the previous element of that vector,
independent of how it was coded. This includes a repeated zero and
the transition from literal/length to distance widths.
-/
namespace RCompress.Deflate.Dynamic.DP
open Wire

abbrev Cell := Option Bits
abbrev Row := List Cell

def Best (a : Alphabet) (prev : Option Nat) (xs : List Nat) (cell : Cell) : Prop :=
  (∀ bits, cell = some bits → Widths a prev xs bits) ∧
  ∀ bits, Widths a prev xs bits → ∃ ys, cell = some ys ∧ ys.length ≤ bits.length

inductive Ready (a : Alphabet) : Option Nat → List Nat → Row → Prop where
  | nil (prev) : Ready a prev [] [some []]
  | step {prev w ws row cell} : Ready a (some w) ws row →
    Best a prev (w :: ws) cell → Ready a prev (w :: ws) (cell :: row)

variable {a : Alphabet} {prev : Option Nat} {w n : Nat} {xs : List Nat} {row : Row}
  {r : Run} {bits : Bits}

theorem Ready.head (ok : Ready a prev xs row) : Best a prev xs row.head?.join := by
  cases ok with
  | nil =>
    constructor
    · intro bs e
      cases e
      exact .done _
    · intro bs _
      exact ⟨[],rfl,Nat.zero_le _⟩
  | step _ best => exact best

theorem Ready.atRun (ok : Ready a (some w) (List.replicate n w ++ xs) row) :
    Best a (some w) xs row[n]?.join := by
  induction n generalizing row with
  | zero => cases row <;> exact ok.head
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append] at ok
    cases ok with
    | step old _ => exact ih old

/-- The entire command vocabulary before checking the supplied alphabet. -/
def allRuns : List Run :=
  (List.range 19).flatMap fun s => (List.range (2^countBits s)).map (Run.mk s)

theorem all_count : allRuns.length = 156 := by decide +kernel

def available (a : Alphabet) (prev : Option Nat) (r : Run) : Bool :=
  decide (r.enabled prev) && decide (a.parse (a.word r.symbol) = some (r.symbol, []))

def options (a : Alphabet) (prev : Option Nat) := allRuns.filter (available a prev)

theorem option_iff : r ∈ options a prev ↔ r.Valid a prev := by
  rw [options,List.mem_filter]
  simp only [available,Bool.and_eq_true,decide_eq_true_eq,Alphabet.parse_iff,List.append_nil,
    and_true]
  constructor
  · rintro ⟨h,enabled,active⟩
    obtain ⟨s,_,mem⟩ := List.mem_flatMap.mp h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact ⟨active,enabled,List.mem_range.mp hx⟩
  · rintro ⟨active,enabled,fit⟩
    exact ⟨List.mem_flatMap.mpr ⟨r.symbol,List.mem_range.mpr (Nat.lt_succ_of_le enabled.1),
      List.mem_map.mpr ⟨r.extra,List.mem_range.mpr fit,rfl⟩⟩,enabled,active⟩

def propose (a : Alphabet) (prev : Option Nat) (xs : List Nat) (row : Row) (r : Run) : Cell :=
  if xs.take r.count = List.replicate r.count (r.value prev) then
    row[r.count-1]?.join.map fun bs => r.bits a ++ bs
  else none

theorem propose_iff : propose a prev xs row r = some bits ↔
    ∃ tail suffix, xs = List.replicate r.count (r.value prev) ++ tail ∧
    row[r.count-1]?.join = some suffix ∧ bits = r.bits a ++ suffix := by
  constructor
  · intro e
    rw [propose] at e
    split at e
    next eq =>
      obtain ⟨suffix,h,rfl⟩ := Option.map_eq_some_iff.mp e
      exact ⟨xs.drop r.count,suffix,by rw [← eq,List.take_append_drop],h,rfl⟩
    next => contradiction
  · rintro ⟨tail,suffix,rfl,h,rfl⟩
    have p := List.take_left (l₁ := List.replicate r.count (r.value prev)) (l₂ := tail)
    rw [List.length_replicate] at p
    simp only [propose,p,↓reduceIte,h,Option.map_some]

def alternatives (a : Alphabet) (prev : Option Nat) (xs : List Nat) (row : Row) :=
  (options a prev).filterMap (propose a prev xs row)

def choose (a : Alphabet) (prev : Option Nat) (xs : List Nat) (row : Row) : Cell :=
  (alternatives a prev xs row).minOn? List.length

theorem step_sound (ready : Ready a (some w) xs row)
    (mem : bits ∈ alternatives a prev (w :: xs) row) : Widths a prev (w :: xs) bits := by
  obtain ⟨r,hr,chosen⟩ := List.mem_filterMap.mp mem
  have valid := option_iff.mp hr
  obtain ⟨tail,suffix,eq,got,rfl⟩ := propose_iff.mp chosen
  rw [show r.count = (r.count-1)+1 by have := r.positive; omega,
    List.replicate_succ,List.cons_append] at eq
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  have sub := ready.atRun.1 _ got
  have step := Widths.step (Run.spec valid) sub
  rw [show r.count = (r.count-1)+1 by have := r.positive; omega,
    List.replicate_succ,List.cons_append] at step
  exact step

theorem step_cover (ready : Ready a (some w) xs row) (code : Widths a prev (w :: xs) bits) :
    ∃ candidate ∈ alternatives a prev (w :: xs) row, candidate.length ≤ bits.length := by
  generalize eq : w :: xs = input at code
  cases code with
  | done => contradiction
  | @step _ v n tail front back cmd rest =>
    obtain ⟨r,valid,rfl,rfl,rfl⟩ := cmd.fields
    rw [show r.count = (r.count-1)+1 by have := r.positive; omega,
      List.replicate_succ,List.cons_append] at eq
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    obtain ⟨ys,choice,bound⟩ := ready.atRun.2 _ rest
    refine ⟨r.bits a ++ ys, List.mem_filterMap.mpr
      ⟨r,option_iff.mpr valid,propose_iff.mpr ⟨tail,ys,rfl,choice,rfl⟩⟩,?_⟩
    simp only [List.length_append]
    omega

theorem choice_best (ready : Ready a (some w) xs row) :
    Best a prev (w :: xs) (choose a prev (w :: xs) row) := by
  constructor
  · intro _ got
    exact step_sound ready (List.minOn?_mem got)
  · intro bs valid
    obtain ⟨_,mem,le⟩ := step_cover ready valid
    exact ⟨_, List.minOn?_eq_some_minOn (List.ne_nil_of_mem mem),
      Nat.le_trans (List.apply_minOn_le_of_mem mem) le⟩

def compute (a : Alphabet) (prev : Option Nat) : List Nat → Row
  | [] => [some []]
  | w :: ws =>
    let tail := compute a (some w) ws
    choose a prev (w :: ws) tail :: tail

theorem compute_ready (a : Alphabet) (prev : Option Nat) (xs : List Nat) :
    Ready a prev xs (compute a prev xs) := by
  induction xs generalizing prev with
  | nil => exact .nil _
  | cons w ws ih => exact .step (ih _) (choice_best (ih _))

def optimize (a : Alphabet) (prev : Option Nat) (xs : List Nat) :=
  (compute a prev xs).head?.join

theorem exact (a : Alphabet) (prev : Option Nat) (xs : List Nat) :
    Best a prev xs (optimize a prev xs) :=
  (compute_ready a prev xs).head

end RCompress.Deflate.Dynamic.DP
