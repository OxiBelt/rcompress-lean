import RCompress.Formats.Brotli.RunDigits
import RCompress.Prefix.Complete

namespace RCompress.Brotli.Run
open Wire PrefixCode

structure Op where
  symbol : Nat
  extra : Nat
  deriving Repr, BEq, DecidableEq

def extraBits (s : Nat) := if s = 16 then 2 else if s = 17 then 3 else 0

def Op.Valid (a : Op) := a.symbol ≤ 17 ∧ a.extra < 2^(extraBits a.symbol)

def Op.effect (a : Op) (r : Repetition) := extend r a.symbol a.extra
def Op.wire (c : Code) (a : Op) := c.word a.symbol ++ low (extraBits a.symbol) a.extra

def Supported (c : Code) (ops : List Op) := ∀ a ∈ ops, c.Active a.symbol
def encode (c : Code) (ops : List Op) := ops.flatMap (Op.wire c)

/-- Semantics of a complete sequence of code-length commands, with
    replacement of the previous repeat count handled by each effect. -/
inductive Expands : Repetition → List Op → List Nat → Repetition → Prop
  | nil (r : Repetition) : Expands r [] [] r
  | cons {r t a ops ws} :
    a.Valid → (a.effect r).width ≤ 15 → Expands (a.effect r).next ops ws t →
    Expands r (a::ops) (List.replicate (a.effect r).count (a.effect r).width ++ ws) t

def mass (d : Nat) (ws : List Nat) := (ws.map (cost d)).sum
def Closed (ws : List Nat) := ws.getLast? ≠ some 0

variable {r s t : Repetition} {a : Op} {c : Code} {ops more : List Op}
  {xs ys ws : List Nat} {k d : Nat}

theorem Op.read (ok : a.Valid) (live : c.Active a.symbol) (r : Repetition) (tail : Bits) :
    (readExtension c r).run (a.wire c ++ tail) = some (a.effect r,tail) := by
  have le := Nat.not_lt.mpr ok.1
  have room := ok.2
  unfold extraBits at room
  simp only [Op.wire,List.append_assoc,readExtension,Grammar.run_bind,Code.consume live,
    Option.bind_some,le,↓reduceIte,Grammar.run_field,Op.effect]
  rw [extraBits,readLow_emit room,Option.bind_some];rfl

theorem singleton (r : Repetition) (ok : a.Valid) (bound : (a.effect r).width ≤ 15) :
    Expands r [a] (List.replicate (a.effect r).count (a.effect r).width) (a.effect r).next := by
  simpa using Expands.cons ok bound (Expands.nil (a.effect r).next)

theorem Expands.append (one : Expands r ops xs s) (two : Expands s more ys t) :
    Expands r (ops++more) (xs++ys) t := by
  induction one with
  | nil => exact two
  | cons ok valid _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact .cons ok valid (ih two)

theorem mass_eq (fit : ∀ w ∈ ws, w ≤ d) : mass d ws = used ws d := by
  induction ws with
  | nil =>
    have empty : used [] d = 0 := by induction d <;> simp [used, *]
    exact empty.symm
  | cons w ws ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp fit
    rw [PM.contribution,← ih tail]
    simp only [mass,List.map_cons,List.sum_cons,cost,head,and_true]
    by_cases pos : w = 0
    · simp [pos]
    · simp [pos,Nat.pos_of_ne_zero pos,Nat.add_comm]

theorem positive_mass (d : Nat) (nonempty : xs ≠ []) (closed : Closed xs) :
    0 < mass d xs := by
  have split := List.dropLast_concat_getLast nonempty
  rw [Closed,List.getLast?_eq_some_getLast nonempty] at closed
  have ne : xs.getLast nonempty ≠ 0 := fun eq => closed (by rw [eq])
  conv => rhs;arg 2;rw [← split]
  simp only [mass,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,cost,ne,
    ↓reduceIte]
  exact Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (Nat.le_add_left ..)

theorem Closed.tail (closed : Closed (xs ++ ys)) : Closed ys := by
  intro zero
  rw [Closed,List.getLast?_append,zero] at closed
  exact closed rfl

theorem mass_replicate (d w k : Nat) (xs : List Nat) :
    mass d (List.replicate k w ++ xs) = k*cost d w + mass d xs := by
  simp [mass,List.sum_replicate_nat]

theorem Expands.read (program : Expands r ops ws t) (code : Supported c ops)
    (size : ws.length ≤ k) (last : Closed ws) (rest : Bits) :
    (lengths c r (mass 15 ws) k).run (encode c ops ++ rest) = some (ws,rest) := by
  induction program generalizing k with
  | nil =>
    cases k <;> simp [lengths,mass,encode]
  | @cons r t a ops ws legal bound tail ih =>
    have pos : 0 < (a.effect r).count := positive ..
    have ne : List.replicate (a.effect r).count (a.effect r).width ++ ws ≠ [] := by
      intro eq
      have h := congrArg List.length eq
      rw [List.length_append,List.length_replicate,List.length_nil] at h;omega
    have full := positive_mass 15 ne last
    rw [List.length_append,List.length_replicate] at size
    rw [mass_replicate] at full ⊢
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨head,next⟩ := List.forall_mem_cons.mp code
      have following := ih next (show ws.length ≤ k by omega) last.tail
      have count : (a.effect r).count ≤ k+1 := by omega
      have within := Nat.le_add_right ((a.effect r).count*cost 15 (a.effect r).width) (mass 15 ws)
      have nonzero := Nat.ne_of_gt full
      have words : encode c (a::ops) = a.wire c ++ encode c ops := rfl
      rw [words,List.append_assoc]
      rw [lengths]
      simp only [nonzero,↓reduceIte,Grammar.run_bind,Op.read legal head,
        Option.bind_some,bound,pos,count,within,and_self,Nat.add_sub_cancel_left,following,size,
        Grammar.run_pure]

end RCompress.Brotli.Run
