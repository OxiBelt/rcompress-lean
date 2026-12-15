import RCompress.Algorithms.Waves.DirectOracle

namespace RCompress.LZ.Wave.Joint
open Direct

variable {σ τ : Type} {g : Tariff σ τ} {w cap : Nat} {domain : Domain}

def Admissible (g : Tariff σ τ) (domain : Domain) (w cap : Nat) (x : Row σ τ) :=
  domain x.tokens ∧ Rebase.required x.tokens ≤ cap ∧ g.Encodes x.tokens x.code ∧
    x.back = Back.priceOf w cap x.tokens

def close (g : Tariff σ τ) (x : Row σ τ) : Option (Solution σ τ) :=
  (g.close x.code).map fun cost => ⟨x.tokens,x.code,(cost,x.back.price)⟩

def finish (g : Tariff σ τ) (xs : List (Row σ τ)) :=
  (Solution.order σ τ).prune (xs.filterMap (close g))

variable {p : Limits} {h out : Bytes} {xs : List (Row σ τ)}
    {x : Row σ τ} {y : Solution σ τ} {q : Price}

def Sound (domain : Domain) (p : Limits) (h out : Bytes) :=
  ∀ ts, domain ts → Expands p h ts out

theorem replay (sound : Sound domain p h out) (wide : 0 < w)
    (ok : Admissible g domain w cap x) (hit : close g x = some y) :
    Real g domain w cap y := by
  obtain ⟨inside,room,code,summary⟩ := ok
  obtain ⟨bits,closed,rfl⟩ := Option.map_eq_some_iff.mp hit
  have valid := sound _ inside
  have actual := Rebase.maximal valid room
  have legal := Direct.live (actual.read valid) wide
  have ⟨plan,len,_⟩ := Direct.optimal legal
  rw [← Period.witness_eq] at plan len
  refine ⟨inside,code,closed,actual,plan,?_⟩
  exact len.trans (by
    rw [← Period.result valid wide,← Back.price_eq wide valid,← summary])

variable [DecidableEq σ]

theorem recover (sound : Sound domain p h out) (wide : 0 < w)
    (front : (Row.order σ τ).Frontier (Admissible g domain w cap) xs) :
    Answer g domain w cap (finish g xs) := by
  apply Answer.prune
  · intro y hit
    obtain ⟨x,mem,eq⟩ := List.mem_filterMap.mp hit
    exact replay sound wide (front.valid x mem) eq
  · rintro q ⟨ts,inside,⟨e,code,closed⟩,ops,program,tasks,valid,eq⟩
    let z : Row σ τ := ⟨ts,e,Back.priceOf w cap ts⟩
    obtain ⟨better,mem,le⟩ :=
      front.covers z ⟨inside,program.required_le,code,rfl⟩
    obtain ⟨charge,hit,low,cheap⟩ := Row.lower (x := better) (y := z) le closed
    have length : z.back.price ≤ q.2 := by
      change (Back.priceOf w cap ts).price ≤ _
      rw [Back.price_eq wide (sound _ inside),← eq]
      exact Period.cheapest (sound _ inside) wide program valid
    refine ⟨⟨better.tokens,better.code,(charge,better.back.price)⟩,?_,low,Nat.le_trans cheap length⟩
    exact List.mem_filterMap.mpr ⟨better,mem,by rw [close,hit,Option.map_some]⟩

end RCompress.LZ.Wave.Joint

namespace RCompress.LZ.Wave.Joint
open Direct

variable {σ τ : Type}

def pool (g : Tariff σ τ) (w cap : Nat) (paths : List (List Token)) :=
  paths.flatMap fun ts =>
    if Rebase.required ts ≤ cap then
      let z := Back.priceOf w cap ts
      (g.all ts).map fun e => Row.mk ts e z
    else []

def projected [DecidableEq σ] (g : Tariff σ τ) (w cap : Nat) (paths : List (List Token)) :=
  finish g ((Row.order σ τ).prune (pool g w cap paths))

variable {domain : Domain} {g : Tariff σ τ} {paths : List (List Token)}
    {w cap : Nat} {x : Row σ τ} {p : Limits} {h out : Bytes}

theorem all_iff (complete : ∀ ts, ts ∈ paths ↔ domain ts) :
    x ∈ pool g w cap paths ↔ Admissible g domain w cap x := by
  rw [pool,List.mem_flatMap]
  constructor
  · rintro ⟨ts,mem,hit⟩
    split at hit
    next room =>
      obtain ⟨e,code,rfl⟩ := List.mem_map.mp hit
      exact ⟨(complete _).mp mem,room,Tariff.exact.mp code,rfl⟩
    next => contradiction
  · rintro ⟨inside,room,code,eq⟩
    refine ⟨x.tokens,(complete _).mpr inside,?_⟩
    rw [ite_eq_left room]
    exact List.mem_map.mpr ⟨x.code,Tariff.exact.mpr code,by rw [← eq]⟩

theorem projected_ok [DecidableEq σ] (complete : ∀ ts, ts ∈ paths ↔ domain ts)
    (legal : Sound domain p h out) (wide : 0 < w) :
    Answer g domain w cap (projected g w cap paths) := by
  apply recover legal wide
  apply Preference.prune_ok
  · exact fun _ hit => (all_iff complete).mp hit
  · exact fun y ok => ⟨_,(all_iff complete).mpr ok,(Row.order σ τ).refl y⟩

end RCompress.LZ.Wave.Joint
