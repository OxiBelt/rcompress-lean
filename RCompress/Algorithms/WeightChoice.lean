import RCompress.Spec.SparseRival
import RCompress.Cost.SparseFallback

namespace RCompress.Zstd.FSE.Sparse
open Huffman Wire

inductive Plan where
  | direct
  | coded (log : Nat) (state : Label)
  deriving BEq, Repr

def Plan.price (ws : List Nat) : Plan → Nat
  | .direct => (ws.length+1)/2
  | .coded d a => a.price d

def Plan.write (ws : List Nat) : Plan → Bytes
  | .direct => directWeights ws
  | .coded d a => (compressedWeights (describe d a.tags) ws).getD []

def menu (precise : Bool) (ws : List Nat) : List Plan :=
  let plain := if ws.length ≤ 128 then [Plan.direct] else []
  let events := wants ws
  let options := [5,6].filterMap fun d => (train precise d events).map (Plan.coded d)
  plain ++ if 2 ≤ ws.length then options else []

def choose (precise : Bool) (ws : List Nat) :=
  ((menu precise ws).minOn? (Plan.price ws)).getD .direct

def send (precise : Bool) (ws : List Nat) := Plan.write ws (choose precise ws)

variable {precise : Bool} {ws widths : List Nat} {d depth : Nat} {a : Label} {p : Plan}

theorem direct_mem : Plan.direct ∈ menu precise ws ↔ ws.length ≤ 128 := by
  rw [menu,List.mem_append]
  split <;> split <;> simp [List.mem_filterMap, *]

theorem coded_mem : Plan.coded d a ∈ menu precise ws ↔
    2 ≤ ws.length ∧ (5 ≤ d ∧ d ≤ 6) ∧ train precise d (wants ws) = some a := by
  have log : d ∈ [5,6] ↔ 5 ≤ d ∧ d ≤ 6 := by simp;omega
  rw [menu,List.mem_append]
  have no : Plan.coded d a ∉ (if ws.length ≤ 128 then [.direct] else []) := by split <;> simp
  rw [or_iff_right no]
  split
  next long =>
    rw [and_iff_right long,List.mem_filterMap,← log]
    constructor
    · rintro ⟨_,mem,hit⟩
      obtain ⟨_,found,eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq;exact ⟨mem,found⟩
    · rintro ⟨mem,hit⟩;exact ⟨_,mem,by rw [hit];rfl⟩
  next => simp [*]

theorem noMore (seen : p ∈ menu precise ws) :
    choose precise ws ∈ menu precise ws ∧
    Plan.price ws (choose precise ws) ≤ Plan.price ws p := by
  rw [choose,List.minOn?_eq_some_minOn (List.ne_nil_of_mem seen),Option.getD_some]
  exact ⟨List.minOn_mem,List.apply_minOn_le_of_mem seen⟩

theorem bounded (precise : Bool) (ok : Complete ws widths depth) :
    choose precise ws ∈ menu precise ws ∧ Plan.price ws (choose precise ws) ≤
      if precise then 107 else 108 := by
  by_cases short : ws.length ≤ 128
  · obtain ⟨mem,best⟩ := noMore (precise := precise) (direct_mem.mpr short)
    rw [Plan.price] at best
    exact ⟨mem,by split <;> omega⟩
  · obtain ⟨t,got,le⟩ := existsTree precise ok
    have seen := coded_mem.mpr ⟨by omega,⟨Nat.le_refl _,by decide⟩,got⟩
    exact ⟨(noMore seen).1,Nat.le_trans (noMore seen).2 le⟩

theorem emit (ok : Complete ws widths depth) (mem : p ∈ menu precise ws)
    (room : Plan.price ws p < 128) :
    Rival ws (Plan.write ws p) ∧ (Plan.write ws p).length = 1+Plan.price ws p := by
  obtain ⟨live,short,_⟩ := Dyadic.mass_limit ok
  cases p with
  | direct =>
    have pos : 0 < ws.length := by
      have low := ok.2.2.2.1
      cases ws
      · exact False.elim (Nat.not_le_of_lt (Nat.two_pow_pos _) low)
      · simp
    rw [Plan.write,Plan.price]
    exact ⟨direct pos (direct_mem.mp mem) live,by
      rw [directWeights,List.length_append,little_length,nibble_count]⟩
  | coded d t =>
    obtain ⟨long,scope,hit⟩ := coded_mem.mp mem
    obtain ⟨valid,eq⟩ := train_sound hit
    have same : t.price d = bytes d (wants ws) t.tags :=
      congrArg (Label.price d) eq
    rw [Plan.price,same] at room
    obtain ⟨_,got,_,len⟩ := written valid scope live long short room
    rw [Plan.write,got,Option.getD_some,Plan.price,same]
    exact ⟨compressed valid scope short got,len⟩

theorem sound (precise : Bool) (ok : Complete ws widths depth) :
    Rival ws (send precise ws) ∧ (send precise ws).length =
      1 + Plan.price ws (choose precise ws) := by
  obtain ⟨mem,limit⟩ := bounded precise ok
  exact emit ok mem (by split at limit <;> omega)

end RCompress.Zstd.FSE.Sparse
