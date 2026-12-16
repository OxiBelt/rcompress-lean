import RCompress.Formats.Deflate.Learned.LearnedStability
import RCompress.Algorithms.Waves.GuardedRing

namespace RCompress.Deflate.Learned
open LZ Wave Wave.Joint

def guarded (b : Model) (r : Request) := Gate.run r.work
  (Gate.full (b.tariff r) b.enabled r.work.restricted r.work.width r.work.cap)

def sparse (b : Model) (r : Request) := Gate.run r.work
  (Gate.prune (Test.flat (b.rate r) b.fixed) b.enabled r.work.restricted r.work.width r.work.cap)

variable {r : Request} {p : Price} {i : Nat} (b : Model)

theorem preserved (wide : 0 < r.width) :
    guarded b r = baseline b r := by
  unfold guarded Gate.run
  rw [Gate.full_search,← unchanged b wide];rfl

theorem guarded_ok (wide : 0 < r.width) : Final b r r.work.routes (guarded b r) := by
  rw [preserved b wide]
  exact ready b wide

theorem sparse_ok (wide : 0 < r.width) : Final b r r.work.routes (sparse b r) :=
  transfer (Gate.solved r.work _ wide)

theorem sparse_prices (wide : 0 < r.width) :
    p ∈ (sparse b r).map Solution.price ↔ p ∈ (guarded b r).map Solution.price :=
  same (sparse_ok b wide) (guarded_ok b wide)

def before (b : Model) (r : Request) (i : Nat) (ts : List Token) :=
  Gate.visits r.work.cap i (solved (b.tariff r) r.work.restricted r.width r.work.cap) ts

def visits (b : Model) (r : Request) (i : Nat) (ts : List Token) :=
  Gate.visits r.work.cap i (solved (guardTariff b r) r.work.restricted r.width r.work.cap)
    (ts.filter b.enabled)

theorem savings (wide : 0 < r.width) (after : r.history.length ≤ i) (ts : List Token) :
    visits b r i ts ≤ before b r i ts := by
  apply Nat.le_trans (Gate.no_extra b.enabled ..)
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    have eq := b.same_rows (r := r) (i := i+t.size) wide (by omega)
    cases h : fits r.work.cap t
    · simpa [Gate.visits,h,before] using ih
    · simp only [before,Gate.visits,List.filter_cons,h,ite_true,List.map_cons,List.sum_cons,eq]
      exact Nat.add_le_add (List.length_filter_le ..) ih

theorem total (wide : 0 < r.width) (after : r.history.length ≤ i) :
    let original := Model.incoming (b.tariff r) r i
    let allowed := Model.incoming (guardTariff b r) r i
    let edges := r.work.restricted.edges i
    visits b r i edges ≤ before b r i edges ∧ allowed.length ≤ original.length ∧
      (Row.order Unit Unit).cost allowed ≤ (Row.order Unit Unit).cost original :=
  ⟨savings b wide after _,b.no_more wide after⟩

end RCompress.Deflate.Learned
