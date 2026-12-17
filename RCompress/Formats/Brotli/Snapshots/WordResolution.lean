import RCompress.Formats.Brotli.Snapshots.PairCensus
import RCompress.Formats.Brotli.Snapshots.ReadOnlyRows
import RCompress.Formats.Brotli.Snapshots.LayoutPrices

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

structure Source where
  dict : Dictionary
  rows : Array RowBank

def make (f : Builder) (cap : Nat) (d : Dictionary) : Source :=
  ⟨d,indexed f d.words cap⟩

def Good (p : Source) :=
  ∃ f k, Verified f ∧ p.rows = indexed f p.dict.words k

theorem prepared {f : Builder} (v : Verified f) (cap : Nat) (d : Dictionary) :
    Good (make f cap d) := ⟨f,cap,v,rfl⟩

def body (p : Source) (n i : Nat) (a : Action) : Bytes :=
  let xs := p.dict.words.fetch n i
  match a with
  | .all op =>
    match resolve p.rows n i xs.length with
    | some z => Tile.execute op true xs (Snapshots.select z op)
    | none => applyUnits op true xs
  | .first op => leading op xs
  | other => other.run xs

theorem bodyEq {p : Source} (ok : Good p) (n i : Nat) (a : Action) :
    body p n i a = a.run (p.dict.words.fetch n i) := by
  obtain ⟨f,k,v,rows⟩ := ok
  cases a with
  | all op =>
    simp only [body,rows,fetchAt v,Action.run]
    by_cases hit : 4 ≤ n ∧ n ≤ 31 ∧ i < k ∧ i < population p.dict.words.depths n
    · rw [ite_eq_left hit];simp only [image,selected,Tile.sameEngine]
    · rw [ite_eq_right hit]
  | first op => exact leadingEq _ _
  | _ => rfl

def fetch (p : Source) (n id : Nat) : Option Bytes := do
  let pop := population p.dict.words.depths n
  if pop = 0 then none else
    let t ← p.dict.transforms[id/pop]?
    return t.lead ++ body p n (id%pop) t.op ++ t.trail

theorem fetchEq {p : Source} (ok : Good p) (n id : Nat) :
    fetch p n id = p.dict.get n id := by
  simp only [fetch,Dictionary.get,bodyEq ok,Transform.run]

def search (n : Nat) : List Source → Nat → Option Bytes
  | [], _ => none
  | p::ps, i =>
    if i < p.dict.capacity n then fetch p n i
    else search n ps (i-p.dict.capacity n)

theorem searchEq {ps : List Source} (ok : ∀ p ∈ ps, Good p) (n i : Nat) :
    search n ps i = Brotli.lookup n (ps.map Source.dict) i := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih =>
    have rest : ∀ x ∈ ps, Good x := fun _ h => ok _ (List.mem_cons_of_mem _ h)
    simp only [search,List.map_cons,Brotli.lookup,fetchEq (ok _ List.mem_cons_self),
      ih rest]

end Palette

end RCompress.Brotli.Snapshots
