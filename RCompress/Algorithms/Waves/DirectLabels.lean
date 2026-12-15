import RCompress.Algorithms.Waves.ReverseTokens
import RCompress.Algorithms.Waves.PreorderPruning

namespace RCompress.LZ.Wave.Joint

/-- One way of prepending a token to an encoded suffix. The tag
    records the physical choice for later reconstruction. -/
structure Offer (σ τ : Type) where
  prior : σ
  tag : τ
  charge : Nat
  deriving Repr, DecidableEq

/-- A right-to-left weighted transducer. Missing transitions and
    an absent terminal price represent unavailable encodings. -/
structure Tariff (σ τ : Type) where
  initial : σ
  offers : Token → σ → List (Offer σ τ)
  finish : σ → Option Nat

structure Encoding (σ τ : Type) where
  state : σ
  tags : List τ
  bits : Nat
  deriving Repr, DecidableEq

namespace Tariff

variable {σ τ : Type} (g : Tariff σ τ)

def empty : Encoding σ τ := ⟨g.initial,[],0⟩

def prepend (e : Encoding σ τ) (o : Offer σ τ) : Encoding σ τ :=
  ⟨o.prior,o.tag::e.tags,o.charge+e.bits⟩

inductive Encodes : List Token → Encoding σ τ → Prop where
  | empty : Encodes [] g.empty
  | cons {ts : List Token} {e : Encoding σ τ} {t : Token} {o : Offer σ τ} :
      Encodes ts e → o ∈ g.offers t e.state → Encodes (t::ts) (prepend e o)

def close (e : Encoding σ τ) := (g.finish e.state).map (fun extra => e.bits+extra)

def Prices (ts : List Token) (cost : Nat) :=
  ∃ e, g.Encodes ts e ∧ g.close e = some cost

def all : List Token → List (Encoding σ τ)
  | [] => [g.empty]
  | t::ts => (all ts).flatMap fun e => (g.offers t e.state).map (prepend e)

variable {g : Tariff σ τ} {ts : List Token} {t : Token} {e : Encoding σ τ}

theorem nil : g.Encodes [] e ↔ e = g.empty := by
  constructor
  · intro h;cases h;rfl
  · rintro rfl;exact .empty

theorem cons : g.Encodes (t::ts) e ↔
    ∃ z, g.Encodes ts z ∧ ∃ o ∈ g.offers t z.state, prepend z o = e := by
  constructor
  · intro h
    cases h with
    | cons prior hit => exact ⟨_,prior,_,hit,rfl⟩
  · rintro ⟨_,prior,_,hit,rfl⟩
    exact .cons prior hit

theorem tags (ok : g.Encodes ts e) : e.tags.length = ts.length := by
  induction ok with
  | empty => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem exact : e ∈ g.all ts ↔ g.Encodes ts e := by
  induction ts generalizing e with
  | nil => rw [all,List.mem_singleton,nil]
  | cons t ts ih =>
    simp only [all,List.mem_flatMap,List.mem_map,ih,cons]

theorem closed {cost : Nat} : cost ∈ (g.all ts).filterMap g.close ↔ g.Prices ts cost := by
  simp only [List.mem_filterMap,exact,Prices]

end Tariff
end RCompress.LZ.Wave.Joint

namespace RCompress.LZ.Wave.Joint
open Direct

structure Row (σ τ : Type) where
  tokens : List Token
  code : Encoding σ τ
  back : Back
  deriving Repr, DecidableEq

namespace Row

variable {σ τ : Type}

def empty (g : Tariff σ τ) : Row σ τ := ⟨[],g.empty,Back.empty⟩

def prepend (w cap : Nat) (t : Token) (x : Row σ τ) (o : Offer σ τ) : Row σ τ :=
  ⟨t::x.tokens,Tariff.prepend x.code o,Back.token w cap t x.back⟩

def le (x y : Row σ τ) :=
  x.code.state = y.code.state ∧ x.code.bits ≤ y.code.bits ∧ Back.Better x.back y.back

def order (σ τ : Type) [DecidableEq σ] : Preference (Row σ τ) where
  le := le
  dec := fun _ _ => by unfold le;infer_instance
  refl x := ⟨rfl,Nat.le_refl _,.refl _⟩
  trans := fun a b => ⟨a.1.trans b.1,Nat.le_trans a.2.1 b.2.1,a.2.2.trans b.2.2⟩

variable {g : Tariff σ τ} {x y : Row σ τ} {o : Offer σ τ} {price w cap : Nat}
    {t : Token} {p : Limits} {h v : Bytes}

theorem earlier (ok : le x y) (a : Back.Good w x.back) (b : Back.Good w y.back)
    (valid : Step p h t v) (cap : Nat) (hit : o ∈ g.offers t y.code.state) :
    o ∈ g.offers t x.code.state ∧ le (prepend w cap t x o) (prepend w cap t y o) :=
  ⟨by rwa [ok.1],rfl,Nat.add_le_add_left ok.2.1 _,Back.safer ok.2.2 a b valid cap⟩

theorem lower (ok : le x y) (hit : g.close y.code = some price) :
    ∃ cost, g.close x.code = some cost ∧ cost ≤ price ∧ x.back.price ≤ y.back.price := by
  obtain ⟨extra,mem,eq⟩ := Option.map_eq_some_iff.mp hit
  subst price
  exact ⟨_,by rw [Tariff.close,ok.1,mem,Option.map_some],
    Nat.add_le_add_right ok.2.1 _,ok.2.2.price⟩

end Row

namespace StateExample

def tariff : Tariff Bool Bool where
  initial := false
  offers t s := match t with
    | .lit 0 => [⟨false,false,if s then 0 else 10⟩]
    | _ => [⟨false,false,0⟩,⟨true,true,1⟩]
  finish _ := some 0

theorem lost :
    (tariff.all [.lit 1]).map Encoding.bits = [0,1] ∧
    (tariff.all [.lit 0,.lit 1]).filterMap tariff.close = [10,1] := by decide +kernel

end StateExample
end RCompress.LZ.Wave.Joint
