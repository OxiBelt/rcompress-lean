import RCompress.Formats.Zstd.Templates.EightPrice

namespace RCompress.Zstd.Templates
open Wire Huffman

def Plan.cost (p : Plan) (n : Nat) :=
  Literals.fee n + ((if p.fresh then Reduction.bound p.origin else 0)+Templates.size n)

theorem Plan.same (p : Plan) (n : Nat) : p.cost n = p.price n := by
  rw [p.precise,cost,Plan.bill,Plan.overhead,Plan.tree]
  split
  · rw [constantSize]
  · rfl

def quick (base : Literals.Scheme) (old : Option Book) (xs : Bytes) :=
  let incumbent := base.select old xs
  match route old xs with
  | none => incumbent
  | some p =>
    let amount := p.cost xs.length
    if amount < incumbent.size then
      ⟨amount,some (Pairs.book p.origin),fun _ => p.write xs⟩
    else incumbent

theorem quick_eq (base : Literals.Scheme) : quick base = addTo base := by
  funext old xs
  simp only [quick,Plan.same,addTo,Plan.improve,Plan.offer]
  cases route old xs <;> rfl

def fast (base : Literals.Scheme) : Literals.Scheme where
  select := quick base
  valid old xs le := by rw [quick_eq];exact (scheme base).valid old xs le

theorem fast_eq (base : Literals.Scheme) : fast base = scheme base := by
  unfold fast scheme
  congr 1
  exact quick_eq base

def build (base : Literals.Scheme) (src : Group.Source) (n : Nat) :=
  Group.frame (Group.withTrees (fast base) src) n

theorem wire (base : Literals.Scheme) (src : Group.Source) (n : Nat) (xs : Bytes) :
    build base src n xs = frame base src n xs := by
  rw [build,fast_eq]
  rfl

end RCompress.Zstd.Templates
