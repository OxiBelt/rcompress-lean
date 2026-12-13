import RCompress.Formats.Brotli.BoundBooks

namespace RCompress.Brotli.Bounded
open Wire

variable {α : Type}

theorem sameGrammar {a b : Grammar α} (cursor : ∀ xs, a.run xs = b.run xs) : a = b := by
  have exact (g : Grammar α) (x : α) (bits : Bits) :
      g.accepts x bits ↔ g.run bits = some (x,[]) := by
    rw [g.run_iff]
    simp
  have equal : a.accepts = b.accepts := by
    funext x bits
    exact propext (by rw [exact,exact,cursor])
  have h := funext cursor
  cases a
  cases b
  rw [Grammar.mk.injEq]
  exact ⟨equal,h⟩

def publish (p : Distances) (bits n : Nat) (out : List Code → α) : Grammar α := do
  let dist ← fused p bits n
  return out dist

def verify (p : Distances) (n : Nat) (out : List Code → α) : Grammar α := do
  let dist ← Grammar.many (prefixCode p.alphabet) n
  if dist.all (distanceBookOK p) then return out dist else Grammar.reject

theorem emit (p : Distances) (n : Nat) (out : List Code → α) :
    publish p 63 n out = verify p n out := by
  apply sameGrammar
  intro xs
  apply Option.ext
  rintro ⟨x,tail⟩
  rw [publish,verify,Grammar.run_bind,Grammar.run_bind]
  constructor
  · intro read
    obtain ⟨⟨cs,bits⟩,hit,done⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨parsed,ok⟩ := fused_iff.mp hit
    have fit : cs.all (distanceBookOK p) := ok
    rw [parsed,Option.bind_some]
    simp only [fit,↓reduceIte]
    exact done
  · intro read
    obtain ⟨⟨cs,bits⟩,hit,done⟩ := Option.bind_eq_some_iff.mp read
    dsimp only at done
    split at done
    next all =>
      exact Option.bind_eq_some_iff.mpr ⟨(cs,bits),fused_iff.mpr ⟨hit,all⟩,done⟩
    next => contradiction

def codingAt (bits : Nat) (large : Bool) : Grammar (Categories × Coding) := do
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
  publish params bits nd (fun dist =>
    (⟨l,i,d⟩,⟨params,modes.toArray,lm,dm,lit.toArray,commands.toArray,dist.toArray⟩))

def wide := codingAt 63

@[csimp] theorem wide_eq : coding = wide := by
  funext large
  unfold wide codingAt
  simp only [emit]
  rfl

end RCompress.Brotli.Bounded
