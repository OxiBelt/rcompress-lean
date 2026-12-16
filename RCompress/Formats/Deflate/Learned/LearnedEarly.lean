import RCompress.Formats.Deflate.Learned.LearnedLocal

namespace RCompress.Deflate.Learned
open LZ Wave Wave.Joint

def guardTariff (b : Model) (r : Request) := (b.tariff r).restrict b.enabled

def early (b : Model) (r : Request) := r.work.solve (guardTariff b r)

variable {r : Request} {b : Model} {xs ys : List Entry} {p : Price}

theorem transfer (ok : Answer (guardTariff b r) r.work.routes r.width r.work.cap xs) :
    Final b r r.work.routes xs := by
  apply Answer.change ((b.tariff r).carry b.enabled ok)
  intro ts _
  constructor
  · rintro ⟨route,pass⟩
    exact ⟨route,(b.supported_iff (r.sound _ route)).mp pass⟩
  · rintro ⟨route,yes⟩
    exact ⟨route,(b.supported_iff (r.sound _ route)).mpr yes⟩

theorem early_ok (b : Model) (wide : 0 < r.width) :
    Final b r r.work.routes (early b r) := transfer (r.work.valid _ wide)

theorem same (one : Final b r r.work.routes xs) (two : Final b r r.work.routes ys) :
    p ∈ xs.map Solution.price ↔ p ∈ ys.map Solution.price :=
  one.exact.trans two.exact.symm

theorem equal_frontiers (b : Model) (wide : 0 < r.width) :
    p ∈ (early b r).map Solution.price ↔ p ∈ (baseline b r).map Solution.price :=
  same (early_ok b wide) (ready b wide)

theorem empty (ok : Final b r r.work.routes xs) (wide : 0 < r.width) :
    xs = [] ↔ ∀ ts, r.work.routes ts → Rebase.required ts ≤ r.work.cap → ¬b.Supported ts := by
  constructor
  · rintro nil ts inside room active
    have src : Sound (legal b r.work.routes) Deflate.limits r.history r.source :=
      fun _ h => r.sound _ h.1
    obtain ⟨x,hit,_⟩ := Flat.covers src wide ok (ts := ts) ⟨inside,active⟩ room
    rw [nil] at hit
    contradiction
  · intro impossible
    cases h : xs with
    | nil => rfl
    | cons y ys =>
      have real := ok.valid y (by rw [h];exact List.mem_cons_self)
      exact (impossible _ real.1.1 real.2.2.2.1.required_le real.1.2).elim

end RCompress.Deflate.Learned
