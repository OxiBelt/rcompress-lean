import RCompress.Formats.Shared.One

namespace RCompress.Shared.One
open Wire Brotli LZ

def chunks (dict : Buffer) (d n : Nat) :=
  let first := dictionaryHead dict d n
  first ++ periodic first d (n-d)

variable {d n len : Nat} {dict : Buffer} {file : File} {s : Standard}

theorem spill (pos : 0 < d) (fit : d ≤ dict.size) :
    chunks dict d n = periodic dict.toList d n := by
  have len := head_size dict fit n
  have total : (chunks dict d n).length = n := by
    rw [chunks,List.length_append,len,periodic_length];omega
  apply List.ext_getElem?
  intro i
  by_cases inside : i < n
  · rw [periodic_read inside,chunks]
    by_cases low : i < d
    · rw [List.getElem?_append_left (by omega),dictionaryHead,List.getElem?_take,
        ite_eq_left (show i < min d n by omega),List.getElem?_drop]
      simp only [lane,origin,Nat.mod_eq_of_lt low,Array.length_toList,
        List.getElem?_eq_getElem (by rw [Array.length_toList];omega :
          dict.size-d+i < dict.toList.length),Option.getD_some]
    · have bound := Nat.mod_lt (i-d) pos
      have eq : min d n = d := by omega
      rw [List.getElem?_append_right (by omega),len,eq,periodic_read (by omega)]
      simp only [lane,origin,len,eq,Nat.sub_self,Nat.zero_add,
        Nat.mod_eq_sub_mod (Nat.le_of_not_gt low),Array.length_toList]
      rw [dictionaryHead,List.getElem?_take,ite_eq_left (by omega),List.getElem?_drop]
  · rw [List.getElem?_eq_none (by omega : (chunks dict d n).length ≤ i),
      List.getElem?_eq_none (by rw [periodic_length];omega)]

theorem periodic_stream (ctx : ContextTables) (src : Sources)
    (pos : 0 < d) (inside : d ≤ src.lz.size) (cap : d ≤ 67108860)
    (lo : 2 ≤ n) (hi : n ≤ 16777216) :
    Stream ctx src true (emit n d n) (periodic src.lz.toList d n) := by
  let e := environment ctx src ⟨16,false⟩
  let finalState : History := ⟨(chunks src.lz d n).toArray,({} : Recent).record (tag d) d⟩
  let seed := dictionaryHead src.lz d n
  have enough : n ≤ d ∨ Copy seed d (periodic seed d (n-d)) := by
    by_cases ok : n ≤ d
    · exact .inl ok
    · exact .inr (periodic_spec pos (by rw [show seed.length = _ from head_size _ inside n];omega))
  have action : CopySpec e {} (ref d n) finalState := by
    refine .shared (j := d) (out := periodic seed d (n-d)) pos inside (Nat.zero_add d).symm
      enough periodic_length ?_
    simp [chunks,seed]
    rfl
  have eq : finalState.bytes.toList = periodic src.lz.toList d n := by
    simp [finalState,spill pos inside]
  rw [← eq]
  exact spec ctx src pos (ordinary pos cap) (by omega) hi (valid lo hi) action
    (by rw [← Array.length_toList,eq,periodic_length])

theorem periodic_roundtrip (s : Standard) {large : Bool} (ok : file.Valid large)
    (pos : 0 < d) (inside : d ≤ file.lz.length) (cap : d ≤ 67108860)
    (lo : 2 ≤ n) (hi : n ≤ 16777216) :
    Shared.decompress s large file.put n (emit n d n) = some (periodic file.lz d n) := by
  rw [via_file _ ok]
  have h := periodic_stream s.context (file.compile s) pos (by simpa [File.compile] using inside) cap lo hi
  exact Brotli.decode_iff.mpr ⟨by simp,by simpa [File.compile] using h⟩

theorem static_stream (ctx : ContextTables) (src : Sources) {out : Bytes}
    (beyond : src.lz.size < d) (cap : d ≤ 67108860)
    (lo : 4 ≤ len) (hi : len ≤ 31) (pos : 0 < out.length) (limit : out.length ≤ 16777216)
    {ds : List Dictionary} (ordered : src.order 0 = some ds)
    (hit : Static len ds (d-src.lz.size-1) out) :
    Stream ctx src true (emit out.length d len) out := by
  let e := environment ctx src ⟨16,false⟩
  have action : CopySpec e {} (ref d len) (({} : History).put out) := by
    apply CopySpec.transformed (ds := ds) (out := out)
    · change 0+src.lz.size < d
      omega
    · exact lo
    · exact hi
    · exact ordered
    · change Static len ds (d-0-src.lz.size-1) out
      exact hit
  have result := spec ctx src (show 0 < d by omega) (ordinary (by omega) cap)
    pos limit (valid (by omega) (by omega)) action (by simp [History.put])
  simpa [History.put] using result

theorem small_wire (pos : 0 < d) (cap : d ≤ 67108860)
    (lo : 2 ≤ len) (hi : len ≤ 16777216) (n : Nat) : (emit n d len).length ≤ 16 := by
  have c := p.bit_limit (ordinary pos cap)
  change p.bits (tag d) ≤ 24 at c
  have width : (Band.selected copies len).width ≤ 24 := by
    obtain ⟨cell,idx,_⟩ := Band.locate copies_ok lo (by omega)
    have all : copies.all (fun x => decide (x.width ≤ 24)) = true := by decide +kernel
    rw [Band.selected_at idx]
    exact of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_of_getElem? idx))
  have small : Uniform.extra n ≤ 2 := by unfold Uniform.extra;grind
  have tail : (Band.tailBits inserts 0).length = 0 := rfl
  simp only [emit,Uniform.write_size,payload,tailOf,q,List.length_append,tail,low_length,
    Bool.toNat_false]
  rw [Band.tailBits,low_length]
  omega

end RCompress.Shared.One
