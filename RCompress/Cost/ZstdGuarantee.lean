import RCompress.Algorithms.ZstdGraph

namespace RCompress.Zstd.Estimate
open Group LZ

/-- An exact wire oracle over full LZ parses with explicit offsets.
    Literal/RLE selection and the entire default FSE section are charged. -/
def serialized (ts : List Token) :=
  (Literals.store (pool ts)).length + (Group.pack (groups 0 ts)).length

def oracle : Source :=
  ⟨fun xs => LZ.best Group.limits [] xs serialized,
    fun xs => LZ.best_valid Group.limits [] xs serialized⟩

theorem oracle_exact (s : Source) (xs : Bytes) :
    trial oracle xs ≤ trial s xs := best_min serialized (s.valid xs)

theorem oracle_covers (s : Source) : Covers (engine oracle false) (engine s false) := by
  intro old new xs _
  rw [trial_length,trial_length]
  exact oracle_exact s xs

theorem oracle_frame (s : Source) (requested : Nat) (xs : Bytes) :
    (frame (engine oracle false) requested xs).length ≤ (frame (engine s false) requested xs).length :=
  frame_mono (oracle_covers s) _ _

def Approx (e f : Engine) :=
  ∀ (s t : Tracks) (xs : Bytes) (last : Bool), xs.length ≤ 131072 →
    23*(pick e s xs last).1.bytes.length ≤ 25*(pick f t xs last).1.bytes.length + 113

theorem approx_plan {e f : Engine} (h : Approx e f) {b n : Nat} {xs : Bytes} (small : b ≤ 131072)
    (fits : xs.length ≤ (n+1)*b) (s t : Tracks) :
    23*(body (plan e b s xs n)).length ≤ 25*(body (plan f b t xs n)).length + 113*(n+1) := by
  induction n generalizing s t xs with
  | zero =>
    simp only [Nat.zero_add,Nat.one_mul] at fits
    simpa [body,plan] using h s t xs true (by omega)
  | succ n ih =>
    rw [Nat.succ_mul] at fits
    have tail : (xs.drop b).length ≤ (n+1)*b := by rw [List.length_drop];omega
    have a := h s t (xs.take b) false (by rw [List.length_take];omega)
    have z := ih tail (pick e s (xs.take b) false).2 (pick f t (xs.take b) false).2
    simp only [body,plan,List.flatMap_cons,List.length_append] at z ⊢
    omega

theorem approx_frame {e f : Engine} (h : Approx e f) (b : Nat) (xs : Bytes) :
    23*(frame e b xs).length + 12 ≤ 25*(frame f b xs).length + 113*(turns xs (width b)+1) := by
  have le := approx_plan h (b := width b) (Nat.min_le_left ..) (enough xs b) noTracks noTracks
  have header : plainHeader.bytes.length = 6 := by decide +kernel
  rw [frame,frame,blocks_eq,blocks_eq,List.length_append,List.length_append,header]
  omega

theorem graph_bound {buckets k depth : Nat} (other : Source) (opt : Bool)
    (present : ∀ xs : Bytes, xs.length ≤ 131072 →
      (graph k buckets depth xs).Route 0 (other.tokens xs)) :
    Approx (engine (source k buckets depth) opt) (engine other false) := by
  intro s t xs last small
  exact bounded _ _ s t last opt small (minimum_on_graph (present xs small))

theorem full_bound (buckets : Nat) (other : Source) (opt : Bool) :
    Approx (engine (source 131072 buckets 131071) opt) (engine other false) := by
  intro s t xs last small
  exact bounded _ _ s t last opt small (unrestricted buckets other xs)

theorem certified_frame (buckets b : Nat) (opt : Bool) (xs : Bytes) :
    23*(frame (engine (source 131072 buckets 131071) opt) b xs).length + 12 ≤
    25*(frame (engine oracle false) b xs).length + 113*(turns xs (width b)+1) :=
  approx_frame (full_bound buckets oracle opt) b xs

theorem portfolio_approx {e f : Engine} (h : Approx e f) (extra : Engine) :
    Approx (portfolio e extra) f := by
  intro s t xs last small
  have share := h s t xs last small
  rw [pick_size] at share
  rw [pick_size,portfolio_size]
  omega

/-- A posteriori lower bound on the explicit offset wire optimum,
    including the header and both plain alternatives. -/
def lower (xs : Bytes) (last : Bool) (numerator : Nat) :=
  3 + min (selectBlock last xs).payload.length ((numerator+824)/200)

theorem lower_bound {numerator : Nat} {xs : Bytes} (other : Source) (t : Tracks) (last : Bool)
    (small : xs.length ≤ 131072) (le : numerator ≤ score other xs) :
    lower xs last numerator ≤ (pick (engine other false) t xs last).1.bytes.length := by
  rw [lower,pick_size,trial_length]
  by_cases shrink : trial other xs < (selectBlock last xs).payload.length
  · have := (trial_bounds other last small).2 shrink
    omega
  · omega

theorem restricted_lower {k buckets depth : Nat} {xs : Bytes} (other : Source)
    (t : Tracks) (last : Bool) (small : xs.length ≤ 131072)
    (path : (graph k buckets depth xs).Route 0 (other.tokens xs)) :
    lower xs last (score (source k buckets depth) xs) ≤
      (pick (engine other false) t xs last).1.bytes.length :=
  lower_bound other t last small (minimum_on_graph path)

theorem oracle_lower (buckets : Nat) {xs : Bytes} (last : Bool) (small : xs.length ≤ 131072) :
    lower xs last (score (source 131072 buckets 131071) xs) ≤
      (pick (engine oracle false) noTracks xs last).1.bytes.length :=
  lower_bound oracle noTracks last small (unrestricted buckets oracle xs)

end RCompress.Zstd.Estimate
