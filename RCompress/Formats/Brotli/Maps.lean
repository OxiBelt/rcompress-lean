import RCompress.Formats.Brotli.Switch
import RCompress.Formats.Brotli.Move
import RCompress.Formats.Brotli.Builtin

namespace RCompress.Brotli
open Wire

def mapRun (code : Code) (rle : Nat) : Grammar (Nat × Nat) := do
  let s ← code.symbol
  if s = 0 then return (0,1)
  if s ≤ rle then
    let extra ← Grammar.field s
    return (0,2^s+extra)
  else return (s-rle,1)

/-- The number of remaining entries is a variant even for a prefix code
    consuming zero bits. Reject an overlong run before allocating it. -/
def expandMap (code : Code) (rle n : Nat) : Grammar (List Nat) := do
  if n = 0 then return []
  let (v,k) ← mapRun code rle
  if 0 < k ∧ k ≤ n then
    let rest ← expandMap code rle (n-k)
    return List.replicate k v ++ rest
  else Grammar.reject
termination_by n
decreasing_by omega

def mapRuns (code : Code) (rle n : Nat) : Grammar (List (Nat × Nat)) := do
  if n = 0 then return []
  let (v,k) ← mapRun code rle
  if 0 < k ∧ k ≤ n then
    let rest ← mapRuns code rle (n-k)
    return (v,k) :: rest
  else Grammar.reject
termination_by n
decreasing_by omega

theorem mapRun_shape {c : Code} {rle v k : Nat} {bs r : Bits}
    (ok : (mapRun c rle).run bs = some ((v,k),r)) : v = 0 ∨ k = 1 := by
  rw [mapRun,Grammar.run_bind] at ok
  obtain ⟨⟨s,_⟩,_,result⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at result
  split at result
  · cases result; exact .inl rfl
  split at result
  · rw [Grammar.run_bind] at result
    obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp result
    cases e
    exact .inl rfl
  · cases result; exact .inr rfl

theorem runs_refine {c : Code} {rle n : Nat} {bs tail : Bits} {rs : List (Nat × Nat)}
    (ok : (mapRuns c rle n).run bs = some (rs,tail)) :
    (∀ x ∈ rs, x.1 = 0 ∨ x.2 = 1) ∧
      (expandMap c rle n).run bs = some (MTF.expand rs,tail) := by
  induction n using Nat.strongRecOn generalizing bs rs with
  | ind n ih =>
    rw [mapRuns] at ok
    rw [expandMap]
    by_cases zero : n = 0
    · simp [zero] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨by simp,by simp [zero,MTF.expand]⟩
    simp only [zero,↓reduceIte,Grammar.run_bind] at ok
    obtain ⟨⟨⟨v,k⟩,r⟩,head,more⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at more
    split at more
    next valid =>
      rw [Grammar.run_bind] at more
      obtain ⟨⟨xs,_⟩,run,done⟩ := Option.bind_eq_some_iff.mp more
      simp only [Grammar.run_pure] at done
      cases done
      obtain ⟨shape,eq⟩ := ih (n-k) (by omega) run
      constructor
      · rw [List.forall_mem_cons]
        exact ⟨mapRun_shape head,shape⟩
      · simp only [zero,↓reduceIte,Grammar.run_bind,head,Option.bind_some,valid,true_and,eq,Grammar.run_pure]
        rfl
    next => contradiction

def covers (n : Nat) (values : List Nat) :=
  values.all (· < n) && (List.range n).all values.contains

theorem covers_iff {n : Nat} {values : List Nat} : covers n values = true ↔
    ∀ i, i ∈ values ↔ i < n := by
  simp only [covers,Bool.and_eq_true,List.all_eq_true,List.mem_range,List.contains_iff_mem,
    decide_eq_true_eq]
  grind

def mapRLE : Grammar Nat := do
  if ← Grammar.bit then return (← Grammar.field 4) + 1
  else return 0

def contextMap (size trees : Nat) : Grammar (Array Nat) := do
  if trees = 1 then return Array.replicate size 0
  let rle ← mapRLE
  let code ← prefixCode (trees+rle)
  let runs ← mapRuns code rle size
  let decoded ← if ← Grammar.bit then
      Grammar.requireSome (MTF.replay (List.range trees) runs)
    else pure (MTF.expand runs)
  if decoded.length = size ∧ covers trees decoded then return decoded.toArray
  else Grammar.reject

theorem map_length {code : Code} {rle n : Nat} {xs : List Nat} {bs r : Bits}
    (ok : (expandMap code rle n).run bs = some (xs,r)) : xs.length = n := by
  induction n using Nat.strongRecOn generalizing xs bs with
  | ind n ih =>
    rw [expandMap] at ok
    split at ok
    next empty => subst n; cases ok; rfl
    next =>
      rw [Grammar.run_bind] at ok
      obtain ⟨⟨⟨v,k⟩,tail⟩,_,rest⟩ := Option.bind_eq_some_iff.mp ok
      dsimp only at rest
      split at rest
      next guard =>
        rw [Grammar.run_bind] at rest
        obtain ⟨⟨ys,t⟩,e,done⟩ := Option.bind_eq_some_iff.mp rest
        simp only [Grammar.run_pure] at done
        cases done
        have h := ih (n-k) (by omega) e
        rw [List.length_append,List.length_replicate,h]
        omega
      next => contradiction

def active (code : Code) (s : Nat) : Bool :=
  decide (code.symbol.run (code.word s) = some (s,[]))

theorem active_iff (code : Code) (s : Nat) : active code s = true ↔ code.Active s := by
  simp [active,Code.exact]

/-- For large windows even an unused but active out-of-range symbol is
    invalid if its maximum possible distance exceeds the format limit. -/
def distanceBookOK (p : Distances) (code : Code) : Bool :=
  !p.large || (List.range p.alphabet).all fun s => decide (p.allowed s) || !active code s

theorem distanceBook_sound {p : Distances} {code : Code} {s : Nat}
    (bound : code.Limited p.alphabet) (ok : distanceBookOK p code = true)
    (mem : code.Active s) : p.allowed s := by
  have lt := bound _ mem
  cases e : p.large with
  | false => exact ⟨lt,.inl e⟩
  | true =>
    simp only [distanceBookOK,e,Bool.not_true,Bool.false_or,List.all_eq_true] at ok
    simpa [(active_iff ..).mpr mem] using ok s (List.mem_range.mpr lt)

structure Categories where
  literals : Category := {}
  commands : Category := {}
  distances : Category := {}

def Categories.covered (s : Categories) :=
  s.literals.covered && s.commands.covered && s.distances.covered

structure Coding where
  params : Distances
  modes : Array Nat
  litMap : Array Nat
  distMap : Array Nat
  literals : Array Code
  commands : Array Code
  distances : Array Code

def coding (large : Bool) : Grammar (Categories × Coding) := do
  let l ← category
  let i ← category
  let d ← category
  let post ← Grammar.field 2
  let direct ← Grammar.field 4
  let params : Distances := ⟨post,direct * 2^post,large⟩
  let modes ← Grammar.fields 2 l.size
  let nl ← small
  let lm ← contextMap (64*l.size) nl
  let nd ← small
  let dm ← contextMap (4*d.size) nd
  let lit ← Grammar.many (prefixCode 256) nl
  let commands ← Grammar.many (prefixCode 704) i.size
  let dist ← Grammar.many (prefixCode params.alphabet) nd
  if dist.all (distanceBookOK params) then
    return (⟨l,i,d⟩,⟨params,modes.toArray,lm,dm,lit.toArray,commands.toArray,dist.toArray⟩)
  else Grammar.reject

def Coding.literal (c : Coding) (kind ctx : Nat) : Option Code := do
  let tree ← c.litMap[64*kind+ctx]?
  c.literals[tree]?

def Coding.distance (c : Coding) (kind copy : Nat) : Option Code := do
  let ctx := min 3 (copy-2)
  let tree ← c.distMap[4*kind+ctx]?
  c.distances[tree]?

end RCompress.Brotli
