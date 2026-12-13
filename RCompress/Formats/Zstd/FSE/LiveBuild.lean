import RCompress.Formats.Zstd.FSE.LiveWalk

namespace RCompress.Zstd.FSE.Compact

variable {l s i : Nat} {es : Entries} {ps : Distribution}

theorem rank {xs : List Nat} (found : xs[i]? = some s) : (xs.take i).count s < xs.count s := by
  have inTail : s ∈ xs.drop i := List.mem_of_getElem? (i := 0)
    (by rw [List.getElem?_drop,Nat.add_zero];exact found)
  have right := List.count_pos_iff.mpr inTail
  have sum := congrArg (List.count s) (List.take_append_drop i xs)
  rw [List.count_append] at sum;omega

theorem correctCell (log : Nat) (key : Nat) (p : Int) (look : es[s]? = some (key,p)) :
    ((es.map (initial log)).toArray)[s]? =
      some ⟨key,(Split.normalized log (massAt (es.map Prod.snd) s)).span 0⟩ := by
  rw [List.getElem?_toArray,List.getElem?_map,massAt,List.getElem?_map,look];rfl

theorem fused_eq (valid : 4 ≤ l) (fits : Fits (2^l) (es.map Prod.snd))
    (several : multiple (es.map Prod.snd)) : fused l es = table l es := by
  have cells : (fused l es).cells = (table l es).cells := by
    apply Array.ext_getElem?
    intro i
    simp only [fused,table,decodeLabels,List.getElem?_toArray,Array.getElem?_map]
    by_cases present : i < 2^l
    · let ss := (symbols l (es.map Prod.snd)).toList
      have within : i < ss.length := by simpa [ss,symbols,scatter_size] using present
      let x := ss[i]
      have found : ss[i]? = some x := List.getElem?_eq_getElem within
      have bound : x < es.length := by simpa using covered valid fits found
      have lookup := List.getElem?_eq_getElem bound
      generalize es[x] = pair at lookup
      obtain ⟨label,p⟩ := pair
      have short := rank found
      unfold ss at short
      rw [symbols_count valid fits] at short
      have small := strict_mass several x
      rw [(putCounts_spec fits).mass] at small
      rw [built_at valid fits found,walk_at _ found (correctCell _ _ _ lookup),
        atRank _ short small]
      simp only [Option.map_some,List.getElem?_map,lookup,Option.getD_some]
    · rw [List.getElem?_eq_none (by simp [length,symbols,scatter_size];omega),
        Array.getElem?_eq_none (by rw [build_size];omega)];rfl
  exact congrArg (fun x => Table.mk l x) cells

theorem fusedBuild (valid : 4 ≤ l) (fits : Fits (2^l) ps)
    (several : multiple ps) : fused l (entries 0 ps) = build l ps := by
  rw [← builds valid fits]
  apply fused_eq valid
  · rw [values];exact fit fits
  · rw [values];simpa [multiple,strip,List.filter_filter] using several

end RCompress.Zstd.FSE.Compact
