import RCompress.Formats.Zstd.Reverse.PriceQuotient
import RCompress.Formats.Zstd.Reverse.PriceTerminal

namespace RCompress.Zstd.Backward.Deferred.Reduce

def terminal : Pattern → Pattern × Nat
  | .nil => (.nil,0)
  | .one a x t => (.one a x (defer a t),collectFive a t)
  | .two a b x y t => (.two a b x y (defer b t),collectFive b t)
  | .three a b c x y z t f => (.three a b c x y z (defer c t) f,collectFive c t)

def Canonical : Pattern → Prop
  | .nil => True
  | .one a _ t => t = true ∨ regular a = false
  | .two _ b _ _ t => t = true ∨ regular b = false
  | .three _ _ c _ _ z t f => z = true ∧ f = false ∧ (t = true ∨ regular c = false)

instance (s : Pattern) : Decidable (Canonical s) := by cases s <;> simp only [Canonical] <;> infer_instance

def reduce (s : Pattern) :=
  let z := shorten s
  let t := terminal z.1
  (t.1,z.2+t.2)

variable {s : Pattern}

theorem terminal_ok (ok : s.Valid) : Equivalent s (terminal s) := by
  cases s with
  | nil => exact Equivalent.self ok
  | one a x t =>
    refine ⟨ok,fun _ h => h,rfl,?_⟩
    intro r l
    simpa [terminal,Pattern.book,due] using correction .zero a x t r l
  | two a b x y t =>
    refine ⟨ok,fun _ h => h,rfl,?_⟩
    intro r l
    have eq := correction (.one a) b y t r l
    simp only [terminal,Pattern.book,due,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  | three a b c x y z t f =>
    refine ⟨ok,fun _ h => h,rfl,?_⟩
    intro r l
    have eq := correction (if f then .two a b else .two b a) c z t r l
    simp only [terminal,Pattern.book,due,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega

theorem reduced (ok : s.Valid) : Equivalent s (reduce s) :=
  (correct ok).thenPay (terminal_ok (correct ok).valid)

theorem canonical (s : Pattern) : Canonical (reduce s).1 := by
  have h := simple s
  change Canonical (terminal (shorten s).1).1
  generalize (shorten s).1 = p at *
  cases p <;> simp [Simple,terminal,Canonical,defer] at * <;> grind

theorem simple_of_canonical {s : Pattern} (h : Canonical s) : Simple s := by
  cases s <;> simp [Canonical,Simple] at * <;> grind

theorem stable (h : Canonical s) : reduce s = (s,0) := by
  cases s <;> simp [Canonical,reduce,shorten,terminal,defer,collectFive] at * <;> grind

theorem idempotent (s : Pattern) : reduce (reduce s).1 = ((reduce s).1,0) :=
  stable (canonical s)

end RCompress.Zstd.Backward.Deferred.Reduce
