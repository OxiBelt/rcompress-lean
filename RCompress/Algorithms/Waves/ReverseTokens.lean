import RCompress.Algorithms.Waves.ReverseJump
import RCompress.Algorithms.Waves.DirectPolicy

namespace RCompress.LZ.Wave.Direct.Back

def token (w cap : Nat) (t : Token) (z : Back) :=
  match t with
  | .lit _ => insert w z
  | .copy d n => copy w cap d n z

def extend (w cap : Nat) (ts : List Token) (z : Back) :=
  ts.foldr (token w cap) z

def priceOf (w cap : Nat) (ts : List Token) := extend w cap ts empty

variable {p : Limits} {h v : Bytes} {ts : List Token} {w cap : Nat}
    {t : Token} {z x y : Back} {a : Carry}

theorem kept (ok : Good w z) (cap : Nat) (t : Token) :
    Good w (token w cap t z) := by
  cases t with
  | lit => exact next ok (Nat.le_refl _)
  | copy => exact copy_good ok _ _ _

theorem holds (ok : Good w z) (cap : Nat) (ts : List Token) :
    Good w (extend w cap ts z) := by
  induction ts with
  | nil => exact ok
  | cons t ts ih => exact kept ih _ _

theorem destination (ok : Good w z) (live : 0 < a.used) (valid : Step p h t v)
    (cap : Nat) :
    (token w cap t z).value a = z.value (Period.token w cap a t) := by
  cases t with
  | lit => exact step ok live _
  | copy => exact copy_value ok live valid.2.2.1 _ _

theorem safer (ok : Better x y) (left : Good w x) (right : Good w y)
    (valid : Step p h t v) (cap : Nat) :
    Better (token w cap t x) (token w cap t y) := by
  rw [exact (kept left _ _) (kept right _ _)]
  intro i pos _
  rw [destination left pos valid,destination right pos valid]
  exact ok.compare _

theorem compose (ok : Good w z) (live : 0 < a.used) (room : a.used ≤ w)
    (valid : Expands p h ts v) (cap : Nat) :
    (extend w cap ts z).value a = z.value (Period.fold w cap a ts) := by
  have wide := Nat.lt_of_lt_of_le live room
  induction valid generalizing a with
  | nil => rfl
  | @cons hist t ts u rest first later ih =>
    have active := Direct.live (Shortcut.step cap first) wide
    have ⟨l,r⟩ := bounded active a live room
    rw [← Period.moved first wide live] at l r
    rw [extend,List.foldr_cons,← extend,destination (holds ok _ _) live first]
    exact ih l r

theorem same (wide : 0 < w) (valid : Expands p h ts v) (cap : Nat) :
    priceOf w cap ts = summarize w (Shortcut.program cap ts) := by
  have active := Direct.live (Shortcut.accurate cap valid) wide
  apply unique (holds (initial wide) _ _) (good wide _)
  intro o pos fit
  rw [compose (initial wide) pos fit valid,Period.folded valid wide pos fit,
    value_empty,read wide active pos]

theorem price_eq (wide : 0 < w) (valid : Expands p h ts v) (cap : Nat) :
    (priceOf w cap ts).price = Period.cost w cap ts := by
  rw [same wide valid,Period.result valid wide,count wide (Direct.live (Shortcut.accurate cap valid) wide)]

end RCompress.LZ.Wave.Direct.Back

namespace RCompress.LZ.Wave.Direct.Back

open Rebase

theorem complete {w : Nat} {p : Limits} {h v : Bytes} {ts : List Token}
    (wide : 0 < w) (valid : Expands p h ts v) (cap b : Nat) :
    Within ts [mode w] (fun _ => 1) b cap ↔
      required ts ≤ cap ∧ (priceOf w cap ts).price ≤ b := by
  rw [price_eq wide valid,Period.decision valid wide]

theorem splitAt (w cap : Nat) (prefixes suffixes : List Token) (z : Back) :
    extend w cap (prefixes++suffixes) z = extend w cap prefixes (extend w cap suffixes z) :=
  List.foldr_append

theorem monotone {w : Nat} {x y : Back} (ok : Better x y)
    (left : Good w x) (right : Good w y)
    {p : Limits} {ts : List Token} {h v : Bytes} (valid : Expands p h ts v)
    (cap : Nat) : Better (extend w cap ts x) (extend w cap ts y) := by
  induction valid with
  | nil => exact ok
  | cons live _ ih => exact safer ih (holds left ..) (holds right ..) live _

end RCompress.LZ.Wave.Direct.Back
