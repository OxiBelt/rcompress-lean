import RCompress.Formats.Zstd.Huffman.Alternating.FrequencyOracle

import RCompress.Formats.Zstd.Huffman.BankWire

namespace RCompress.Zstd.Huffman.Alternating
open Wire FSE

variable {ws widths : List Nat} {depth : Nat} {raw : Bytes} {b : Book}

theorem recover (h : Complete ws widths depth) :
    (widths.map (asWidth depth)).dropLast = ws := by
  obtain ⟨_,_,_,_,_,last,_,_,limited,_,rfl⟩ := h
  have identity : (ws++[last]).map (asWidth depth ∘ asWidth depth) =
      (ws++[last]).map id := by
    apply List.map_congr_left
    intro w mem
    have := limited w mem
    simp only [Function.comp_apply,id_eq,asWidth]
    repeat' first | omega | split
  rw [List.map_map,identity,List.map_id,List.dropLast_concat]

theorem all : Rival (menu 12) ws raw ↔ WeightSpec ws raw := by
  constructor
  · rintro ⟨p,_,valid⟩;exact Method.valid valid
  · intro h
    apply exhaustive.mpr
    rcases allMethods h with direct|⟨d,form⟩
    · exact .inl direct
    · exact .inr ⟨d,(eligible form).1.2.2.2.1,form⟩

def oracle (ws : List Nat) := emit (menu 12) ws

theorem optimum (h : Complete ws b.widths b.depth) :
    ∃ winner, oracle ws = some winner ∧ BookSpec b winner ∧
      winner.length ≤ 108 ∧ ∀ other, BookSpec b other → winner.length ≤ other.length := by
  obtain ⟨ok,exact,cap⟩ := Dyadic.send_spec h
  obtain ⟨best,hit,le⟩ := possible (all.mpr ok)
  obtain ⟨_,spec,minimum⟩ := successful hit
  refine ⟨_,hit,⟨_,spec,h⟩,by omega,?_⟩
  rintro other ⟨xs,wire,tree⟩
  have eq := (recover tree).symm.trans (recover h)
  subst xs
  exact minimum _ (all.mpr wire)

end RCompress.Zstd.Huffman.Alternating
