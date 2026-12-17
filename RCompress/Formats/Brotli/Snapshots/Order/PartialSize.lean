import RCompress.Formats.Brotli.Snapshots.Order.PartialRow

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

variable {u : Nat} {xs : List Nat}

theorem earlierBytes (pos : 0 < u) (xs order : List Nat) :
    (((family u xs).earlier.map (rank order)).map Page.charge).sum =
      u*sumWidth (family u xs).earlier order := by
  have full (page : List Nat) (mem : page ∈ (family u xs).earlier.map (rank order)) :
      page.length = 8*u := by
    obtain ⟨ys,h,rfl⟩ := List.mem_map.mp mem
    rw [rank,List.length_map,previous pos xs ys h]
  rw [multiple full,List.map_map]
  rfl

theorem lastBytes (order last : List Nat) :
    Page.charge (rank order last) = (width order last * last.length + 7)/8 := by
  rw [Page.charge,width,rank,List.length_map]

theorem bill (pos : 0 < u) (xs order : List Nat) :
    Page.Ends.cost u (rank order xs) = (family u xs).price u order := by
  by_cases h : xs = []
  · subst xs
    simp [Page.Ends.cost,Page.Ends.headerBytes,Page.splitRows,Page.amount,Family.price,Point.bytes,
      Point.payload,Point.total,Family.point,Family.pages,family,Page.view,width,rank,
      sumWidth,Narrow.width,Narrow.space]
  · have count : (family u xs).pages = Page.amount (8*u) xs.length := by
      rw [Family.pages,portions]
      exact Nat.sub_add_cancel (live u h)
    rw [Page.Ends.cost,storage,splitRank,layout u h,List.map_append,List.map_singleton,
      List.map_append,List.sum_append,earlierBytes pos,List.map_singleton,List.sum_singleton,
      lastBytes,Family.price,Point.bytes,count,Family.joined]
    rfl

theorem physical (pos : 0 < u) (xs order : List Nat) :
    (Page.Ends.build u (rank order xs)).bytes = (family u xs).price u order := by
  rw [Page.Ends.exactCost,bill pos]

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
