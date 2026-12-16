import RCompress.Formats.Zstd.Templates.Schedule.Robust.ExitWork

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

/-- No fixed weighting. Three kinds of resource plus an actual
    emitted length are compared on the same source. -/
structure Point where
  width : Nat
  horizon : Nat
  policy : Option Nat
  bytes : Nat
  retained : Nat
  writes : Nat
  probes : Nat
  deriving BEq, Repr, DecidableEq

def metric (w h : Nat) (policy : Option Nat) (xs : Bytes) : Point :=
  let groups := batches h w xs
  let slots := 241*groups.length+work (jobs (pieces w xs))
  let retained := (groups.map (fun p => p.flatten.length)).foldl max 0
  match policy with
  | none => ⟨w,h,none,6+bill none groups,retained,slots,0⟩
  | some b =>
    let q := extraWork b none groups
    ⟨w,h,some b,6+(stream b none groups).cost,retained,slots+q.seeds,q.checked⟩

def code (w h : Nat) (policy : Option Nat) (xs : Bytes) :=
  match policy with
  | none => buffered h w xs
  | some b => encode b h w xs

theorem bytes (w h : Nat) (p : Option Nat) (xs : Bytes) :
    (metric w h p xs).bytes = (code w h p xs).length := by
  cases p with
  | none =>
    obtain ⟨_,_,fit,live⟩ := split_spec w xs
    exact (framed h fit live .rfc).2.symm
  | some b => exact (wireCost b _).symm

theorem memory (w h : Nat) (p : Option Nat) (xs : Bytes) :
    (metric w h p xs).retained ≤ max h 1 * Group.width w := by
  cases p <;> exact residentCap w h xs

theorem recovered (w h : Nat) (p : Option Nat) (xs : Bytes) (rule : WindowRule) :
    readSeriesFast (Group.profile rule) xs.length (code w h p xs) = some xs := by
  cases p with
  | none => exact bufferedRound _ _ _ _ _ (Nat.le_refl _)
  | some b => exact roundtrip b h w xs rule (Nat.le_refl _)

end Robust

end RCompress.Zstd.Templates.Schedule
