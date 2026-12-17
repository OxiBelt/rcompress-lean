import RCompress.Formats.Zstd.Catalogue.Allocation.CompatibleManifest
import RCompress.Formats.Zstd.Catalogue.Relabel.WholeRewrite

namespace RCompress.Zstd.Catalogue.Allocation
open Relabel

def remap {c : Contract} (a : Store c) (es : List Entry) (f : Route) (xs : Bytes) :
    Option (Store c × Bytes) := do
  let b ← (provision c (shifted f es)).toOption
  let ys ← Relabel.rewrite a.settings b.settings f xs
  return (b,ys)

variable {c : Contract} {a b : Store c} {es : List Entry} {fs : List Frame}
  {f : Route} {pool : List Nat} {xs ys out : Bytes}

theorem remapIff :
    remap a es f xs = some (b,ys) ↔
    provision c (shifted f es) = .ok b ∧ Relabel.rewrite a.settings b.settings f xs = some ys := by
  rw [remap]
  cases opened : provision c (shifted f es) with
  | error => simp [Except.toOption]
  | ok t =>
    simp only [Except.toOption,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq,Except.ok.injEq]
    grind

theorem possibleRoute (scope : c.scope = .localUse) (left : provision c es = .ok a)
    (wire : Series fs xs) (ne : xs ≠ []) (ok : Joined (FrameOutput a.settings) fs out)
    (legal : Legal fs (es.map Entry.slot) pool f) (small : FiniteIds pool) :
    ∃ b ys, remap a es f xs = some (b,ys) := by
  obtain ⟨b,right⟩ := prepared scope left legal.1.1 small
  have all := eligibleAll left right legal small ok
  have len := wire.count
  obtain ⟨ys,got,_⟩ := walkEq wire (Nat.le_refl _) (fuel := xs.length/8) (by omega) all
  refine ⟨b,ys,remapIff.mpr ⟨right,?_⟩⟩
  rwa [Relabel.rewrite,ite_eq_right ne]

theorem exactResponse (hit : remap a es f xs = some (b,ys)) (k : Nat) :
    Zstd.decode a.settings k xs = Zstd.decode b.settings k ys :=
  Relabel.roundTrip (remapIff.mp hit).2 k

end RCompress.Zstd.Catalogue.Allocation
