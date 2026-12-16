import RCompress.Formats.Brotli.Reference.MinimumFile

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

theorem onlyOne {α : Type} (put : α → Bytes) {price : Nat} {xs : List α}
    (small : (xs.flatMap put).length < 2*price) {x y : α}
    (left : x ∈ xs) (right : y ∈ xs) (xhi : price ≤ (put x).length)
    (yhi : price ≤ (put y).length) : x = y := by
  apply Classical.byContradiction
  intro ne
  have := twoCosts put left right ne
  omega

theorem same {t : Shared.Tables} {d e : Dictionary}
    (words : wordCost t < 2*131100) (recipes : recipeCost t < 2*769)
    (one : Selected t d) (two : Selected t e) : d = e := by
  obtain ⟨u,m,a,n,x,y,rfl⟩ := one
  obtain ⟨v,p,b,q,i,j,rfl⟩ := two
  have eq := onlyOne Words.put words m p x i
  have tags := onlyOne Recipes.put recipes n q y j
  rw [eq,tags]

theorem identical {s : Standard} {large : Bool} {file : Shared.File} {n id : Nat}
    {out raw : Bytes} (h : Beyond s large file n id out)
    (encoded : Shared.File.WireWord large file raw)
    (small : raw.length < exclusiveSize) :
    ∃ d ds, (file.compile s).order 0 = some (d::ds) ∧
      wellFormed d ∧ (∀ e ∈ ds, e = d) ∧ Static n (d::ds) id out := by
  obtain ⟨wc,rc,all⟩ := restrict h encoded small
  obtain ⟨ds,ordered,_,well,index,perm⟩ := rawCapacity h
  obtain ⟨ts,found,hit⟩ := h.lookup
  rw [ordered] at found
  cases found
  cases ds with
  | nil => rw [mass] at index;omega
  | cons d ds =>
    refine ⟨_,_,ordered,well _ List.mem_cons_self,?_,hit⟩
    intro e mem
    exact same wc rc (all e (perm.mem_iff.mp (List.mem_cons_of_mem _ mem)))
      (all d (perm.mem_iff.mp List.mem_cons_self))

end Boundary

end RCompress.Brotli.Singleton
