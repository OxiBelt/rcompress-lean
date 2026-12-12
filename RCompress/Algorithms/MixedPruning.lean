import RCompress.Algorithms.Pruning
import RCompress.Pipeline.Mixed

/-!
The direct-only wave classes are not safe for the mixed scheduler.
Substitute the actual optimal work in the record pass. Here the second
Cost coordinate counts weighted wave work rather than raw waves.
-/
namespace RCompress.LZ
open Exchange

def mixWork (w u v n d : Nat) := work u v (optimize (min d w) w n u v)

def mixedCharge (price : Token → Nat) (w u v : Nat) (t : Token) : Cost :=
  match t with
  | .lit _ => ⟨price t, u, 0⟩
  | .copy d n => ⟨price t, mixWork w u v n d, d⟩

def mixedDs (p : Limits) (w u v : Nat) (h s : Bytes) (n : Nat) :=
  records (mixWork w u v n) (n*u+1) (distances p h s n)

def mixed (p : Limits) (w u v : Nat) : Selector := edges p (mixedDs p w u v)

variable {p : Limits} {w d : Nat} {price : Token → Nat}

theorem mixWork_le (hw : 0 < w) (hd : 0 < d) (u v n : Nat) :
    mixWork w u v n d ≤ n*u := by
  have ok : cover (min d w) w n (n,0) := by
    simp only [cover, Nat.zero_mul, Nat.add_zero]
    exact Nat.le_mul_of_pos_right _ (by omega)
  simpa [mixWork, work] using optimal (by omega) hw ok u v

theorem mixed_bound (hw : 0 < w) (u v n : Nat) (p : Limits) (h s : Bytes) :
    (mixedDs p w u v h s n).length ≤ w := by
  apply record_count (fun d => min d w - 1)
  · intro x hx
    omega
  · intro x hx y hy eq
    have px := (mem_distances.mp hx).2.2.1
    have py := (mem_distances.mp hy).2.2.1
    unfold mixWork
    rw [show min x w = min y w by omega]

theorem mixed_pruning (hw : 0 < w) (ordered : OrderedPrice p price) (u v : Nat) :
    Pruning (mixedCharge price w u v) (mixed p w u v) (full p) := by
  constructor
  · intro h s t mem
    cases t with
    | lit _ => exact lit_edge.mpr (lit_edge.mp mem)
    | copy _ _ =>
      obtain ⟨len, keep⟩ := copy_edge.mp mem
      exact copy_edge.mpr ⟨len, (record_mem keep).1⟩
  · intro h s t mem
    cases t with
    | lit b => exact ⟨.lit b, lit_edge.mpr (lit_edge.mp mem), rfl, .refl _⟩
    | copy d n =>
      obtain ⟨hn, hd⟩ := copy_edge.mp mem
      have hv := mem_distances.mp hd
      obtain ⟨e, keep, le, cheaper⟩ := record_cover (distance_order p h s n) hd
        (Nat.lt_succ_of_le (mixWork_le hw hv.2.2.1 u v n))
      have he := mem_distances.mp (record_mem keep).1
      exact ⟨.copy e n, copy_edge.mpr ⟨hn, keep⟩, rfl,
        ordered e d n he.2.2.1 le hv.1, cheaper, le⟩

theorem mixed_exact (hw : 0 < w) (ordered : OrderedPrice p price) (u v : Nat)
    (h s : Bytes) (c : Cost) :
    c ∈ frontier (candidates (mixed p w u v) h s (mixedCharge price w u v)) ↔
    Cost.Efficient (Attainable p h s (bill (mixedCharge price w u v))) c :=
  ((mixed_pruning hw ordered u v).frontier h s c).trans oracle_exact

/-- Distance four and five both need three direct waves. Only five can
    combine one direct and one indexed wave to cover eleven bytes. -/
theorem classes_differ :
    waves 6 11 4 = waves 6 11 5 ∧ mixWork 6 2 3 11 4 = 6 ∧ mixWork 6 2 3 11 5 = 5 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem stale_pruning_loss :
    let h : Bytes := List.replicate 6 0
    let s : Bytes := List.replicate 11 0
    let p : Limits := ⟨6,11,11⟩
    let c : Cost := ⟨12,5,5⟩
    let score := mixedCharge (fun t => match t with | .lit _ => 8 | .copy .. => 12) 6 2 3
    c ∈ oracle p h s (bill score) ∧
    c ∉ frontier (candidates (reduced p 6) h s score) ∧
    c ∈ frontier (candidates (mixed p 6 2 3) h s score) := by
  decide +kernel

end RCompress.LZ
