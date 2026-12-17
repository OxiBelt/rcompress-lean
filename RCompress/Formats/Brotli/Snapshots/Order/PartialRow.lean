import RCompress.Formats.Brotli.Snapshots.Order.ShortWork
import RCompress.Formats.Brotli.Snapshots.Order.AlignedPages

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

/-- Split once, sharing the input array. An empty row has an empty sentinel tail. -/
def family (u : Nat) (xs : List Nat) : Family :=
  let p := 8*u
  let a := xs.toArray
  let k := Page.amount p xs.length-1
  ⟨(List.range k).map (Page.chunk a p),Page.chunk a p k⟩

variable {n u : Nat} {xs : List Nat}

theorem portions (u : Nat) (xs : List Nat) :
    (family u xs).earlier.length = Page.amount (8*u) xs.length-1 := by
  simp [family]

theorem live (u : Nat) (nz : xs ≠ []) : 0 < Page.amount (8*u) xs.length := by
  simp [Page.amount,nz]

theorem layout (u : Nat) (nz : xs ≠ []) :
    Page.splitRows (8*u) xs = (family u xs).earlier ++ [(family u xs).terminal] := by
  have h := live u nz
  let m := Page.amount (8*u) xs.length
  have eq : List.range m = List.range (m-1) ++ [m-1] := by
    rw [←List.range_succ,show (m-1).succ = m by unfold m;omega]
  unfold m at eq
  simp only [family,Page.splitRows,eq,List.map_append,List.map_singleton]

theorem previous (pos : 0 < u) (xs : List Nat) :
    ∀ ys ∈ (family u xs).earlier, ys.length = 8*u := by
  intro ys hit
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp hit
  have lt : i < Page.amount (8*u) xs.length-1 := List.mem_range.mp h
  exact Page.Ends.priorFull (by omega) (by omega)

theorem short (u : Nat) (xs : List Nat) : (family u xs).terminal.length ≤ 8*u := by
  simp only [family,Page.length]
  exact Nat.min_le_left ..

theorem valid (pos : 0 < u) (ok : xs ⊆ List.range n) : (family u xs).Valid n := by
  by_cases nz : xs = []
  · subst xs
    simp [family,Family.Valid,Admitted,Page.view,Page.amount]
  · have h := admitted ok (show 0 < 8*u by omega)
    rw [layout u nz] at h
    exact ⟨fun _ mem => h _ (List.mem_append_left _ mem),
      h _ (List.mem_append_right _ List.mem_cons_self)⟩

theorem ready (pos : 0 < u) (len : xs.length ≤ 32768) : (family u xs).Room := by
  have low : Page.amount (8*u) xs.length ≤ 4096 :=
    (Page.minimal (by omega : 0 < 8*u)).mpr (by omega)
  rw [Family.fits,portions];omega

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
