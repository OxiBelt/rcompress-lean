import RCompress.Formats.Shared.Search.Trade.CostAntichain

namespace RCompress.Shared.Search.Trade
open Brotli Share

structure Summary (xs : List Point) (P : Point → Prop) : Prop where
  valid : ∀ p ∈ xs, P p
  complete : ∀ p, P p → ∃ q ∈ xs, q.bill.Fits p.bill

def Together (P Q : Point → Prop) (p : Point) :=
  ∃ a b, P a ∧ Q b ∧ p = a.join b

def cross (xs ys : List Point) := xs.flatMap fun a => ys.map a.join

variable {xs ys : List Point} {P Q : Point → Prop}

theorem Summary.filter (h : Summary xs P) : Summary (thin xs) P := by
  refine ⟨fun p mem => h.valid p (subset xs mem),?_⟩
  intro p hp
  obtain ⟨q,mem,le⟩ := h.complete p hp
  obtain ⟨r,kept,low⟩ := covers mem
  exact ⟨r,kept,low.trans le⟩

theorem Summary.either (x : Summary xs P) (y : Summary ys Q) :
    Summary (xs++ys) (fun p => P p ∨ Q p) := by
  constructor
  · intro p mem
    exact (List.mem_append.mp mem).imp (x.valid p) (y.valid p)
  · rintro p (left|right)
    · obtain ⟨q,mem,le⟩ := x.complete _ left
      exact ⟨q,List.mem_append_left _ mem,le⟩
    · obtain ⟨q,mem,le⟩ := y.complete _ right
      exact ⟨q,List.mem_append_right _ mem,le⟩

theorem Summary.paired (x : Summary xs P) (y : Summary ys Q) :
    Summary (cross xs ys) (Together P Q) := by
  constructor
  · intro p mem
    obtain ⟨a,ha,tail⟩ := List.mem_flatMap.mp mem
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp tail
    exact ⟨a,b,x.valid _ ha,y.valid _ hb,rfl⟩
  · rintro p ⟨a,b,ha,hb,rfl⟩
    obtain ⟨s,u,i⟩ := x.complete _ ha
    obtain ⟨t,v,j⟩ := y.complete _ hb
    exact ⟨s.join t,List.mem_flatMap.mpr ⟨s,u,List.mem_map.mpr ⟨t,v,rfl⟩⟩,i.add j⟩

theorem separated {a b : Point} (h : Clean xs) (i : a ∈ xs) (j : b ∈ xs)
    (fit : a.bill.Fits b.bill) : a = b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp i with rfl|later
    · rcases List.mem_cons.mp j with rfl|more
      · rfl
      · exact ((head b more).1 fit).elim
    · rcases List.mem_cons.mp j with rfl|more
      · exact ((head a later).2 fit).elim
      · exact ih tail later more

end RCompress.Shared.Search.Trade
