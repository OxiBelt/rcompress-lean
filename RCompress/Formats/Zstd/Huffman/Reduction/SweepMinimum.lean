import RCompress.Formats.Zstd.Huffman.Reduction.PhysicalQuotes

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

abbrev Best := Option (Method × Nat)

def improve (p : Method) : Option Nat → Best → Best
  | none, prior => prior
  | some n, none => some (p,n)
  | some n, some (q,m) => if n ≤ m then some (p,n) else some (q,m)

def reduceAt (methods : List Method) (ws : List Nat) :=
  methods.foldr (fun p => improve p (p.price ws)) none

def Good (methods : List Method) (ws : List Nat) : Best → Prop
  | none => ∀ p ∈ methods, p.price ws = none
  | some (p,n) => p ∈ methods ∧ p.price ws = some n ∧
    ∀ q ∈ methods, ∀ m, q.price ws = some m → n ≤ m

theorem add {methods : List Method} {ws : List Nat} {prior : Best}
    (good : Good methods ws prior) (p : Method) :
    Good (p::methods) ws (improve p (p.price ws) prior) := by
  cases prior with
  | none =>
    rw [Good] at good
    cases e : p.price ws with
    | none => exact List.forall_mem_cons.mpr ⟨e,good⟩
    | some n =>
      refine ⟨List.mem_cons_self,e,?_⟩
      intro q h m quoted
      rcases List.mem_cons.mp h with rfl|mem
      · rw [e] at quoted;cases quoted;exact Nat.le_refl _
      · rw [good _ mem] at quoted;contradiction
  | some item =>
    obtain ⟨q,m⟩ := item
    obtain ⟨hit,cost,all⟩ := good
    have next := List.mem_cons_of_mem p hit
    cases e : p.price ws with
    | none =>
      refine ⟨next,cost,?_⟩
      intro r h k price
      rcases List.mem_cons.mp h with rfl|mem
      · rw [e] at price;contradiction
      · exact all r mem k price
    | some n =>
      rw [improve]
      split
      next le =>
        refine ⟨List.mem_cons_self,e,?_⟩
        intro r h k price
        rcases List.mem_cons.mp h with rfl|mem
        · rw [e] at price;cases price;exact Nat.le_refl _
        · exact Nat.le_trans le (all r mem k price)
      next gt =>
        refine ⟨next,cost,?_⟩
        intro r h k price
        rcases List.mem_cons.mp h with rfl|mem
        · rw [e] at price;cases price;omega
        · exact all r mem k price

theorem best (methods : List Method) (ws : List Nat) :
    Good methods ws (reduceAt methods ws) := by
  induction methods with
  | nil => simp [Good,reduceAt]
  | cons p ps ih => exact add ih p

end RCompress.Zstd.Huffman.Reduction
