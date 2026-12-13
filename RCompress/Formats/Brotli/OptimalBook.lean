import RCompress.Formats.Brotli.TinyWriter

namespace RCompress.Brotli.Run
open Wire PrefixCode Aux Tiny

/-- Optimize the whole prefix description for an explicit complete
    main alphabet. Trailing zero widths can be present or omitted.
    Ties favor simple codes. -/
def describe (limit : Nat) (ws : List Nat) : Option Bits :=
  let ds := trim ws
  (simpleWires limit ds ++ (write ds).toList).minOn? List.length

def BestHeader (limit : Nat) (ws : List Nat) (xs : Bits) :=
  (∃ c, (prefixCode limit).accepts c xs ∧ Canonical c ws) ∧
  ∀ other ys, (prefixCode limit).accepts other ys → Has other ws → xs.length ≤ ys.length

variable {limit : Nat} {ws : List Nat} {xs : Bits}

namespace Aux

def writeFrom (M : Menu) (limit : Nat) (ws : List Nat) :=
  let ds := trim ws
  (Tiny.simpleWires limit ds ++ (fromMenu M ds).toList).minOn? List.length

variable {M : Menu} {ys : Bits}

theorem Accurate.compare (h : Accurate M) (ok : Input limit ws) :
    ∃ xs, (Tiny.simpleWires limit ws ++ (fromMenu M ws).toList).minOn? List.length = some xs ∧
      BestHeader limit ws xs ∧ xs.length ≤ 38+4*ws.length := by
  obtain ⟨x,found,accepted,small,cost⟩ := h.main ok
  rw [found]
  let all := Tiny.simpleWires limit ws ++ (some x).toList
  have one : x ∈ all := List.mem_append_right _ (List.mem_cons_self ..)
  let y := all.minOn List.length (List.ne_nil_of_mem one)
  have wins (z : Bits) (m : z ∈ all) : y.length ≤ z.length := List.apply_minOn_le_of_mem m
  refine ⟨y,List.minOn?_eq_some_minOn (List.ne_nil_of_mem one),⟨?_,?_⟩,Nat.le_trans (wins x one) small⟩
  · have hit : y ∈ all := List.minOn_mem
    rcases List.mem_append.mp hit with simple|complexForm
    · exact Tiny.sound simple
    · have eq : y = x := by simpa using complexForm
      exact ⟨_,eq.symm ▸ accepted,canonical_book ok⟩
  · intro c ys yes same
    rcases either_form ok same yes with ⟨tail,rfl,read⟩|⟨o,mem,le⟩
    · exact wins _ (List.mem_append_left _ (Tiny.accepts_all ok same read))
    · exact Nat.le_trans (wins x one) (Nat.le_trans (cost o mem) le)

theorem Accurate.optimal (h : Accurate M) (size : ws.length ≤ limit) (fit : Fits ws 15)
    (full : used ws 15 = 32768) :
    ∃ xs, writeFrom M limit ws = some xs ∧ BestHeader limit ws xs ∧
      xs.length ≤ 38+4*(trim ws).length := by
  have input := trimmed fit full
  have ok : Input limit (trim ws) := { input with size := Nat.le_trans input.size size }
  obtain ⟨out,selected,⟨⟨c,read,canonical⟩,compare⟩,max⟩ := h.compare ok
  refine ⟨out,selected,⟨⟨c,read,?_⟩,?_⟩,max⟩
  · have h := (Canonical.pad (n := ws.length)).mpr canonical
    rwa [(trim_ok _).2.2] at h
  · intro other ys got same
    have h : Has other (paddedTo ws.length (trim ws)) := by rwa [(trim_ok _).2.2]
    exact compare _ _ got (Has.pad.mp h)

theorem agree (a : BestHeader limit ws xs) (b : BestHeader limit ws ys) :
    xs.length = ys.length := by
  obtain ⟨⟨c,first,shape⟩,left⟩ := a
  obtain ⟨⟨d,second,widths⟩,right⟩ := b
  exact Nat.le_antisymm (left d _ second widths.has) (right c _ first shape.has)

end Aux

theorem compare_formats (ok : Input limit ws) :
    ∃ xs, (simpleWires limit ws ++ (write ws).toList).minOn? List.length = some xs ∧
      BestHeader limit ws xs ∧ xs.length ≤ 38+4*ws.length :=
  baseline.compare ok

/-- Every accepted description is compared by symbol support and
    active word lengths. The result emits canonical bits. -/
theorem optimal_description (size : ws.length ≤ limit) (fit : Fits ws 15)
    (full : used ws 15 = 32768) :
    ∃ xs, describe limit ws = some xs ∧ BestHeader limit ws xs ∧
      xs.length ≤ 38+4*(trim ws).length :=
  baseline.optimal size fit full

theorem chosen_best (size : ws.length ≤ limit) (fit : Fits ws 15)
    (full : used ws 15 = 32768) (found : describe limit ws = some xs) :
    BestHeader limit ws xs ∧ xs.length ≤ 38+4*(trim ws).length := by
  obtain ⟨bits,hit,ok⟩ := optimal_description size fit full
  rw [found] at hit
  cases hit
  exact ok

end RCompress.Brotli.Run
