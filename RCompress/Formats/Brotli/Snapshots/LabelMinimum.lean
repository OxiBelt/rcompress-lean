import RCompress.Formats.Brotli.Snapshots.LocalLabels
import RCompress.Formats.Brotli.Snapshots.StandaloneMinimum
import RCompress.Core.NarrowValues

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

theorem widthEq {book vs : List UInt64} (ok : Represents book vs) :
    Wire.Narrow.width (ranks book vs) = bits book.length := by
  have iff (b : Nat) : Wire.Narrow.width (ranks book vs) ≤ b ↔ bits book.length ≤ b := by
    rw [Wire.Narrow.minimum,Snapshots.width]
    constructor
    · intro h
      by_cases fits : book.length ≤ 2^b
      · exact fits
      · have := h (2^b) ((onto ok _).mpr (by omega))
        omega
    · exact fun bound _ hit => Nat.lt_of_lt_of_le (live ok hit) bound
  exact Nat.le_antisymm ((iff _).mpr (Nat.le_refl _)) ((iff _).mp (Nat.le_refl _))

/-- A local descriptor gets only a label. Its decoder knows the
    dictionary row but receives neither a word index nor payload. -/
def Coded (ws : List Bytes) (b : Nat) :=
  ∃ write : Nat → Fin (2^b), ∃ query : Fin (2^b) → Pair,
    ∀ i xs, ws[i]? = some xs → query (write i) = image xs

def index (book : List UInt64) (b : Nat) (v : UInt64) : Fin (2^b) :=
  ⟨book.idxOf v%2^b,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem exactWidth {ws : List Bytes} {n : Nat} (shape : ∀ x ∈ ws, x.length = n)
    (fit : n ≤ 32) (m : Tile.Layout) (b : Nat) :
    Coded ws b ↔ bits (support (labels m ws)).length ≤ b := by
  rw [Snapshots.width]
  let vs := labels m ws
  let book := support vs
  constructor
  · rintro ⟨write,query,ok⟩
    let recover := fun j => Tile.packMasks (query j).1 (query j).2
    have sub : vs ⊆ (List.finRange (2^b)).map recover := by
      intro v h
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp h
      obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
      exact List.mem_map.mpr ⟨write i,List.mem_finRange _,by simp [recover,ok i x hit,packed]⟩
    simpa [vs] using smallest _ _ sub
  · intro small
    let save := fun i : Nat => index book b (vs[i]?.getD 0)
    let load := fun j : Fin (2^b) => unpack n (book[j.val]?.getD 0)
    refine ⟨save,load,?_⟩
    intro i x hit
    have h : vs[i]? = some (stamp m x) := by simp [vs,labels,hit]
    have mem := List.mem_of_getElem? h
    have value : book[book.idxOf (stamp m x)]? = some (stamp m x) := read (canonical vs) mem
    have bound := Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (coverage vs mem)) small
    have len := shape x (List.mem_of_getElem? hit)
    simp only [save,load,h,Option.getD_some,index,Nat.mod_eq_of_lt bound,value,book]
    rw [←len]
    exact readback m (by omega)

end Palette

end RCompress.Brotli.Snapshots
