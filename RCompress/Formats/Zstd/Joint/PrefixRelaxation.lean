import RCompress.Formats.Zstd.Joint.PrefixSelector
import RCompress.Formats.Zstd.Joint.OrderedContext
import RCompress.Formats.Zstd.Joint.FeasibleSteps
import RCompress.Algorithms.Waves.PreferenceTrace

namespace RCompress.Zstd.Joined.Stored.Compact.Context
open LZ Wave Joint Box

structure Method where
  compute : Bool → Nat → Ledger → Ledger → Bool
  sound : ∀ u i x y, compute u i x y ↔ Lower u i x y

def direct : Method := ⟨brute,fun _ _ _ _ => Context.exact⟩
def grid : Method := ⟨reduced,fun _ _ _ _ => reduced_iff⟩
def projected : Method := ⟨fast,fun _ _ _ _ => fast_iff⟩
def ordered : Method := ⟨Sweep.decideAt,fun _ _ _ _ => Sweep.decision⟩

def better (u : Bool) (x y : Entry) :=
  x.code.state.prior = y.code.state.prior ∧
  Lower u x.code.state.prior x.code y.code ∧ Direct.Back.Better x.back y.back

variable {u : Bool} {x y z : Entry}

theorem trans (a : better u x y) (b : better u y z) : better u x z := by
  refine ⟨a.1.trans b.1,a.2.1.trans ?_,a.2.2.trans b.2.2⟩
  rw [a.1];exact b.2.1

theorem stronger (old : Row.le x y) (u : Bool) : better u x y :=
  ⟨congrArg Position.prior old.1,from_box (Box.same old.1 old.2.1 _ _),old.2.2⟩

namespace Method

variable (m : Method)

def test (u : Bool) (x y : Entry) :=
  if Direct.Back.Better x.back y.back then
    x.code.state.prior == y.code.state.prior &&
      m.compute u x.code.state.prior x.code y.code
  else false

theorem iff_better (u : Bool) (x y : Entry) : m.test u x y ↔ better u x y := by
  rw [test]
  split <;> simp [*,better,m.sound]

def order (u : Bool) : Preference Entry where
  le := better u
  dec x y := decidable_of_iff _ (m.iff_better u x y)
  refl _ := ⟨rfl,.refl _ _ _,.refl _⟩
  trans := Context.trans

variable {a : Graph} {w cap i : Nat} {t : Token}

theorem lift (ok : BitPath.Live a) (legal : Law.SoundRoutes a)
    (wide : 0 < w) (edge : a.Allowed i t)
    (one : Viable (machine u a.input.size).tariff a w cap (i+t.size) x)
    (two : Viable (machine u a.input.size).tariff a w cap (i+t.size) y)
    (old : better u x y)
    {v : Offer Position Unit} (hit : v ∈ (machine u a.input.size).tariff.offers t y.code.state) :
    ∃ z ∈ (machine u a.input.size).tariff.offers t x.code.state,
      better u (Row.prepend w cap t x z) (Row.prepend w cap t y v) := by
  obtain rfl := List.mem_singleton.mp hit
  have left := Context.ready ok legal edge.1.move.2 one
  have right := Context.ready ok legal edge.1.move.2 two
  have prior := old.2.1
  rw [left.shape.1] at prior
  have next := Context.earlier ok edge left right prior
  have pos (r : Ledger) (ready : Ready u (i+t.size) r) :
      (extend u t r).state.prior = i := by
    simp only [extend,act,ready.shape.1,Nat.add_sub_cancel]
  refine ⟨_,List.mem_singleton.mpr rfl,(pos _ left).trans (pos _ right).symm,?_,
    Direct.Back.safer old.2.2 (one.good wide) (two.good wide) edge.1 cap⟩
  change Lower u (extend u t x.code).state.prior (extend u t x.code) (extend u t y.code)
  rw [pos _ left]
  exact next

def model (u : Bool) {a : Graph} (ok : BitPath.Live a) (legal : Law.SoundRoutes a)
    {w : Nat} (wide : 0 < w) (cap : Nat) :
    Relax (machine u a.input.size).tariff a w cap where
  order _ := m.order u
  same _ _ _ h := stronger h _
  earlier _ _ edge _ _ x y low _ hit := lift ok legal wide edge x y low hit
  close i x y old cost paid := by
    change some (y.code.bits+complete u y.code.state) = some cost at paid
    cases paid
    exact ⟨_,rfl,complete_le old.1 old.2.1,old.2.2.price⟩

end Method
end RCompress.Zstd.Joined.Stored.Compact.Context
