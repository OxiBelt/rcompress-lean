import RCompress.Formats.Brotli.Snapshots.StandaloneMinimum
import RCompress.Formats.Brotli.Segmentation.SafeTail

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

def select (p : Pair) : Rewrite → List Bool
  | .shift _ => p.1
  | .ferment => p.2

theorem selected (xs : Bytes) (op : Rewrite) :
    select (observe (0,0) xs) op = flags op 0 xs := by
  cases op with
  | ferment => rfl
  | shift p => exact (Segment.Tile.shiftEq p xs 0).symm

def Reports (n b : Nat) :=
  ∃ save : Bytes → Fin (2^b), ∃ load : Fin (2^b) → Rewrite → List Bool,
    ∀ xs : Bytes, xs.length = n → ∀ op, load (save xs) op = flags op 0 xs

theorem queryWidth (n b : Nat) : Reports n b ↔ Stores n (0,0) b := by
  constructor
  · rintro ⟨save,load,eq⟩
    exact ⟨save,fun i => (load i (.shift 0),load i .ferment),fun xs len =>
      Prod.ext (eq xs len _) (eq xs len _)⟩
  · rintro ⟨save,load,eq⟩
    refine ⟨save,fun i => select (load i),?_⟩
    intro xs len op
    simp only [eq xs len,selected]

theorem tight (last b : Nat) :
    (∀ n, n ≤ last → Reports n b) ↔ bits (fast last).a ≤ b := by
  rw [←fastRoot,width,show total last = mass last (0,0) from totalEq last]
  simp only [queryWidth,capacity]
  exact ⟨fun h => h last (Nat.le_refl _),fun hi _ le => Nat.le_trans (monotone _ le) hi⟩

theorem smallCap (b : Nat) : (∀ n, n ≤ 24 → Reports n b) ↔ 33 ≤ b := by
  rw [tight,show bits (fast 24).a = 33 by decide +kernel]

theorem fullCap (b : Nat) : (∀ n, n ≤ 31 → Reports n b) ↔ 42 ≤ b := by
  simp only [queryWidth,fresh]

theorem edits {n b : Nat} (ok : Reports n b) :
    ∃ save : Bytes → Fin (2^b), ∃ load : Fin (2^b) → Rewrite → List Bool,
    ∀ xs : Bytes, xs.length = n → ∀ op every,
        Tile.execute op every xs (load (save xs) op) = applyUnits op every xs := by
  obtain ⟨save,load,eq⟩ := ok
  exact ⟨save,load,fun xs h op every => (congrArg (Tile.execute op every xs) (eq xs h op)).trans
    (Tile.sameEngine op every xs)⟩

end RCompress.Brotli.Snapshots
