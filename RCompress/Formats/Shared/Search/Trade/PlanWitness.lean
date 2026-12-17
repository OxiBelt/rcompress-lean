import RCompress.Formats.Shared.Search.Trade.AllProjections

namespace RCompress.Shared.Search.Trade
open Brotli Share

def pick : List (Job × Path) → Selection
  | [] => fun _ => .scan
  | (j,p)::rs => fun k => if k = j then p else pick rs k

def restore (p : Point) := pick p.route

theorem assigned {rs : List (Job × Path)} {j : Job} {a : Path}
    (ok : (rs.map Prod.fst).Nodup) (mem : (j,a) ∈ rs) : pick rs j = a := by
  induction rs with
  | nil => contradiction
  | cons x rs ih =>
    obtain ⟨i,b⟩ := x
    rw [List.map_cons,List.nodup_cons] at ok
    rcases List.mem_cons.mp mem with e|tail
    · cases e
      simp [pick]
    · have distinct : j ≠ i := by
        intro e
        subst i
        exact ok.1 (List.mem_map.mpr ⟨_,tail,rfl⟩)
      simp only [pick,ite_eq_right distinct]
      exact ih ok.2 tail

variable {ts : Tariffs} {js : List Job} {p : Point}

def frontier (ts : Tariffs) (js : List Job) := (program ts js).solve

theorem intact (ok : js.Nodup) (used : (program ts js).Has p) :
    Compatible p (restore p) :=
  fun _ _ mem => assigned (exactlyOnce ok used).1 mem

theorem upper (ok : js.Nodup) (used : (program ts js).Has p) :
    (measure ts js (restore p)).Fits p.bill :=
  (realizes ts js).safe p used _ (intact ok used)

theorem readback (ok : js.Nodup) (mem : p ∈ frontier ts js) :
    measure ts js (restore p) = p.bill := by
  have safe := upper ok ((program ts js).represents.valid p mem)
  obtain ⟨q,entry,exact⟩ := (realizes ts js).covers (restore p)
  have best := ((program ts js).efficient p.bill).mp ⟨_,mem,rfl⟩
  exact (best.2 _ ⟨q,entry,exact⟩ safe).symm

theorem available (ts : Tariffs) (js : List Job) (sel : Selection) :
    ∃ p ∈ frontier ts js, p.bill.Fits (measure ts js sel) := by
  obtain ⟨p,h,eq⟩ := (realizes ts js).covers sel
  rw [← eq]
  exact (program ts js).represents.complete p h

end RCompress.Shared.Search.Trade
