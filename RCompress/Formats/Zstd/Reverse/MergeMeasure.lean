import RCompress.Formats.Zstd.Reverse.MergeCharge

namespace RCompress.Zstd.Backward.Fuse
open LZ

structure Ledger where
  output : List Token
  checks : Nat
  merged : Nat
  deriving Repr, DecidableEq

def tick (t : Token) (m : Ledger) : Ledger :=
  match t, m.output with
  | .copy d x, .copy e y::us =>
    if d = e then ⟨.copy d (x+y)::us,m.checks+1,m.merged+1⟩
    else ⟨t::m.output,m.checks+1,m.merged⟩
  | _,_ => ⟨t::m.output,m.checks,m.merged⟩

def measured (ts : List Token) := ts.foldr tick ⟨[],0,0⟩

theorem task (t : Token) (m : Ledger) :
    (tick t m).output = add t m.output ∧
    (tick t m).output.length + (tick t m).merged = m.output.length + m.merged + 1 ∧
    (tick t m).merged ≤ m.merged + ((tick t m).checks - m.checks) ∧
    m.checks ≤ (tick t m).checks ∧ (tick t m).checks ≤ m.checks+1 := by
  cases m with
  | mk u c k =>
    cases t with
    | lit => simp [tick,add,Nat.add_assoc,Nat.add_comm]
    | copy d x =>
      cases u with
      | nil => simp [tick,add,Nat.add_comm]
      | cons a us =>
        cases a with
        | lit => simp [tick,add];omega
        | copy e y =>
          by_cases same : d = e <;> simp [tick,add,same] <;> omega

theorem account (ts : List Token) :
    (measured ts).output = fold ts ∧ (measured ts).output.length + (measured ts).merged = ts.length ∧
    (measured ts).merged ≤ (measured ts).checks ∧ (measured ts).checks ≤ ts.length-1 := by
  induction ts with
  | nil => exact ⟨rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩
  | cons t ts ih =>
    have ⟨eq,len,num,bound⟩ := ih
    have ⟨out,size,rate,lo,hi⟩ := task t (measured ts)
    rw [show measured (t::ts) = tick t (measured ts) by rfl,List.length_cons]
    refine ⟨out.trans (congrArg (add t) eq),by omega,by omega,?_⟩
    by_cases start : ts = []
    · subst ts;cases t <;> exact Nat.le_refl _
    have positive := List.length_pos_iff.mpr start
    omega

theorem exact (ts : List Token) : (measured ts).merged = drop ts (fold ts) := by
  have ⟨eq,len,_⟩ := account ts
  have split := (related ts).balance
  rw [eq] at len
  unfold drop
  omega

theorem charged (ts : List Token) :
    (measured ts).checks + Joined.count (fold ts) ≤ ts.length-1 + Joined.count ts := by
  have h := (account ts).2.2.2
  have old := (related ts).balance
  have le := (related ts).order
  rcases le with e|lt
  · rw [e];omega
  · omega

end RCompress.Zstd.Backward.Fuse
