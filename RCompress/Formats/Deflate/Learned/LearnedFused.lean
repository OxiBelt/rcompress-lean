import RCompress.Formats.Deflate.Learned.LearnedLayouts
import RCompress.Formats.Deflate.Learned.LearnedWork

namespace RCompress.Deflate.Learned.Quote
open LZ Wave Wave.Joint RCompress.Wire

variable {b : Model} {t : Token} {r : Request} {i : Nat}

theorem positive (x y : Nat) : 0 < reserve x y ↔ 0 < x := by
  rw [reserve]
  split <;> omega

theorem both (x y : Nat) : 0 < combine x y ↔ 0 < x ∧ 0 < y := by
  rw [combine]
  split <;> omega

theorem enabled (b : Model) (k : Layout) (legal : permitted fixedLL fixedD (some t)) :
    0 < reader b k t ↔ b.enabled t := by
  rw [prices b k legal]
  cases t with
  | lit u => rw [literal,Model.enabled,decide_eq_true_eq]
  | copy d n =>
    obtain ⟨lo,hi,pos,cap,_⟩ := legal
    rw [copy b pos cap lo hi,both,lengthPrice,distancePrice,positive,positive,
      Model.enabled,decide_eq_true_eq]

theorem exact_fee (k : Layout) (r : Request) (legal : permitted fixedLL fixedD (some t))
    (ok : b.enabled t) : reader b k t = b.rate r t := by
  rw [prices b k legal,Model.rate]
  cases t with
  | lit u =>
    rw [literal]
    exact (Reprice.active (of_decide_eq_true ok)).symm
  | copy d n =>
    obtain ⟨lo,hi,pos,cap,_⟩ := legal
    rw [Model.enabled,decide_eq_true_eq] at ok
    rw [copy b pos cap lo hi,lengthPrice,distancePrice,reserve,reserve,ite_eq_right
      (Nat.ne_of_gt ok.1),ite_eq_right (Nat.ne_of_gt ok.2),combine]
    simp only [Reprice.fees,Reprice.price,Reprice.matchFee,Reprice.offsetFee,
      Reprice.active ok.1,Reprice.active (show 0 < PrefixCode.width b.books.distances
        (Band.find d offsets) from ok.2),table pos cap]
    rw [ite_eq_left (by have := ok.1;have := ok.2;omega)]
    rfl

theorem bounded (b : Model) (k : Layout) (legal : permitted fixedLL fixedD (some t)) :
    reader b k t ≤ 48 := by
  by_cases active : b.enabled t
  · let q : Request := ⟨[],[],0,0,0,0⟩
    rw [exact_fee k q legal active]
    exact Model.one ((Model.permission legal).mp active) _
  have := mt (enabled b k legal).mp active
  omega

theorem edge (mem : t ∈ r.work.restricted.edges i) :
    permitted fixedLL fixedD (some t) :=
  fixed_permitted (HistoryGraph.allowed.mp (Graph.edges_iff.mp mem)).1.1

/-- The price and its eligibility test share a single read per edge. -/
def offer (rate : Token → Nat) (w cap i : Nat) (fetch : Lookup Unit Unit) (t : Token) :=
  if Joint.fits cap t then
    let cost := rate t
    if 0 < cost then (fetch (i+t.size)).map fun y =>
      Row.prepend w cap t y ⟨(),(),cost⟩
    else []
  else []

theorem one (b : Model) (k : Layout) (r : Request) (fetch : Lookup Unit Unit)
    (legal : permitted fixedLL fixedD (some t)) :
    offer (reader b k) r.width r.work.cap i fetch t =
      proposals (guardTariff b r) r.width r.work.cap i fetch t := by
  rw [offer,proposals]
  split
  · by_cases ok : b.enabled t
    · dsimp only
      rw [ite_eq_left ((enabled b k legal).mpr ok),exact_fee k r legal ok]
      simp only [guardTariff,Tariff.restrict,ok,ite_true,Model.tariff,Flat.tariff]
      induction fetch (i+t.size) with
      | nil => rfl
      | cons y ys ih => simp [ih]
    · dsimp only
      rw [ite_eq_right (mt (enabled b k legal).mp ok)]
      simp only [guardTariff,Tariff.restrict,ite_eq_right ok,List.map_nil]
      induction fetch (i+t.size) with
      | nil => rfl
      | cons y ys ih => rw [List.flatMap_cons,← ih];rfl
  · rfl

end RCompress.Deflate.Learned.Quote
