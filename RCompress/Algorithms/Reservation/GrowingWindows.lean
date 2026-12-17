import RCompress.Algorithms.Reservation.GrowingShared

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

theorem stored (q : Settings) (ctx : ContextTables) (src : Sources) (ext : Bool)
    {xs : Bytes} (parts : List Bytes) (shape : parts.flatten = store xs) :
    Growth.decode q ctx src ext parts = if xs.length ≤ q.limit then some xs else none :=
  recover (store_spec ..) q parts shape

theorem large (q : Settings) (s : Standard) {flag : Bool}
    {d : Shared.File} (ok : d.Valid flag) {w : Window} (valid : w.Valid true)
    {xs : Bytes} (parts : List Bytes) (shape : parts.flatten = Shared.windowStore w xs) :
    shared q s flag d.put parts = if xs.length ≤ q.limit then some xs else none := by
  have decoded := Shared.window_roundtrip s d valid (Nat.le_refl xs.length)
  have spec := (Brotli.decode_iff.mp decoded).2
  rw [withPreset q s ok]
  exact recover spec q parts shape

theorem huge {w : Window} (q : Settings) (high : q.limit ≤ w.size) :
    q.plan (max 2 w.size) = q.policy.plan q.limit ∧
      (q.plan (max 2 w.size)).length ≤ q.limit.log2+2 := by
  have eq : q.bound (max 2 w.size) = q.limit :=
    Nat.min_eq_right (by omega)
  rw [Settings.plan,eq]
  exact ⟨rfl,q.policy.depth _⟩

end RCompress.Brotli.Growth
