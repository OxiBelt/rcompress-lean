import RCompress.Formats.Zstd.FSE.LiveScatter

namespace RCompress.Zstd.FSE.Compact

def decodeLabels (keys : Array Nat) (t : Table) : Table :=
  ⟨t.log,t.cells.map (fun cell => {cell with symbol := keys[cell.symbol]?.getD 0})⟩

def table (log : Nat) (es : Entries) :=
  decodeLabels (es.map Prod.fst).toArray (build log (es.map Prod.snd))

variable {l i s : Nat} {ps : Distribution}

theorem masses (valid : 4 ≤ l) (ok : Fits (2^l) ps) (i : Nat) :
    massAt ps (original 0 ps i) = massAt (strip ps) i := by
  rw [← symbols_count valid ok,← symbols_count valid (fit ok),label valid ok,count]

theorem covered (valid : 4 ≤ l) (ok : Fits (2^l) ps)
    (used : (symbols l ps).toList[i]? = some s) : s < ps.length := by
  have pos := List.count_pos_iff.mpr (List.mem_of_getElem? used)
  rw [symbols_count valid ok] at pos
  apply Nat.lt_of_not_ge
  intro large
  rw [massAt,List.getElem?_eq_none large] at pos
  contradiction

theorem builds (valid : 4 ≤ l) (ok : Fits (2^l) ps) :
    table l (entries 0 ps) = build l ps := by
  rw [table,values,decodeLabels]
  have cells : ((build l (strip ps)).cells.map fun cell =>
      {cell with symbol := (entries 0 ps |>.map Prod.fst |>.toArray)[cell.symbol]?.getD 0}) =
      (build l ps).cells := by
    apply Array.ext_getElem?
    intro i
    rw [Array.getElem?_map]
    by_cases present : i < 2^l
    · have pos : i < (symbols l (strip ps)).toList.length := by
        simpa [symbols,scatter_size] using present
      let x := (symbols l (strip ps)).toList[i]
      have found : (symbols l (strip ps)).toList[i]? = some x := List.getElem?_eq_getElem pos
      have orig : (symbols l ps).toList[i]? = some (original 0 ps x) := by
        rw [label valid ok,List.getElem?_map,found];rfl
      have short := covered valid (fit ok) found
      rw [built_at valid (fit ok) found,built_at valid ok orig,masses valid ok,
        label valid ok,← List.map_take,count]
      simp only [Option.map_some,List.getElem?_toArray,stored _ _ short,Option.getD_some]
    · rw [Array.getElem?_eq_none (by rw [build_size];omega),
        Array.getElem?_eq_none (by rw [build_size];omega)];rfl
  rw [cells];rfl

theorem occupancy {n : Nat} (ok : Fits n ps) : (entries 0 ps).length ≤ n := by
  have count : (strip ps).length ≤ n := by
    induction ps generalizing n with
    | nil => exact Nat.zero_le _
    | cons x ps ih =>
      rw [Fits] at ok
      have smaller := ih ok.2.2.2
      by_cases zero : x = 0
      · subst x;simpa [strip] using smaller
      · rw [strip,List.filter_cons,ite_eq_left (bne_iff_ne.mpr zero),List.length_cons,← strip]
        have : 0 < x.natAbs := Int.natAbs_pos.mpr zero
        omega
  simpa only [← values ps 0,List.length_map] using count

end RCompress.Zstd.FSE.Compact
