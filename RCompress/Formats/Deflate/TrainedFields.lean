import RCompress.Formats.Deflate.Trained
import RCompress.Formats.Deflate.Packed

namespace RCompress.Deflate.Training
open LZ Wire PrefixCode RCompress.Deflate.Dynamic

structure Tables where
  ll : Array Reservoir
  dd : Array Reservoir

def tables (b : Books) : Tables := ⟨Packed.table 286 b.ll.word,Packed.table 30 b.dd.word⟩

def field (t : Tables) : Token → Reservoir
  | .lit b => Packed.code t.ll b.toNat
  | .copy d n =>
    (Packed.appendCode t.ll 257 (Arithmetic.length n)).join
      (Packed.appendCode t.dd 0 (Arithmetic.distance d))

def ending (t : Tables) := Packed.code t.ll 256

variable {b : Books} {ts : List Token} {t : Token} {i : Nat}

theorem size (b : Books) : (tables b).ll.size + (tables b).dd.size = 316 := by
  simp [tables,Packed.table]

theorem length_code (b : Books) {n : Nat} (lo : 3 ≤ n) (hi : n ≤ 258) :
    Packed.appendCode (tables b).ll 257 (Arithmetic.length n) =
      Reservoir.ofBits (b.ll.word (lengthSymbol n) ++ Band.tailBits lengths n) := by
  obtain ⟨_,hit,_,_,fits⟩ := Band.locate lengths_valid lo (by omega)
  rw [Arithmetic.length_eq lo hi]
  exact Packed.append_eq hit fits (Nat.lt_succ_of_le (length_range lo hi).2)

theorem distance_code (b : Books) {d : Nat} (lo : 1 ≤ d) (hi : d ≤ 32768) :
    Packed.appendCode (tables b).dd 0 (Arithmetic.distance d) =
      Reservoir.ofBits (b.dd.word (Band.find d offsets) ++ Band.tailBits offsets d) := by
  obtain ⟨_,hit,_,_,fits⟩ := Band.locate distances_valid lo (by omega)
  rw [Arithmetic.distance_eq lo hi]
  simpa only [tables,Nat.zero_add] using Packed.append_eq (f := b.dd.word) (base := 0)
    (count := 30) hit fits (by rw [Nat.zero_add];exact distance_range lo hi)

theorem field_eq (ok : permitted b.ll b.dd (some t)) :
    field (tables b) t = Reservoir.ofBits (emit b.ll b.dd (some t)) := by
  cases t with
  | lit v =>
    have lt := v.toNat_lt
    exact Packed.code_eq b.ll.word (by omega : v.toNat < 286)
  | copy d n =>
    obtain ⟨lo,hi,small,big,_⟩ := ok
    rw [field,length_code b lo hi,distance_code b small big,← Reservoir.ofBits_append]
    simp [emit,List.append_assoc]

theorem ending_eq (b : Books) :
    ending (tables b) = Reservoir.ofBits (emit b.ll b.dd none) :=
  Packed.code_eq _ (by decide : 256 < 286)

theorem word_limit {ws : List Nat} (ok : Fits ws 15) (i : Nat) :
    (word .shorterFirst ws i).length ≤ 15 := by
  rw [book_size,width]
  cases hit : ws[i]? with
  | none => exact Nat.zero_le _
  | some v => exact ok.2 _ (List.mem_of_getElem? hit)

theorem field_limit (ok : permitted b.ll b.dd (some t)) :
    (field (tables b) t).Valid ∧ (field (tables b) t).size ≤ 48 := by
  rw [field_eq ok]
  refine ⟨Reservoir.ofBits_valid _,?_⟩
  change (emit b.ll b.dd (some t)).length ≤ 48
  have ll (s : Nat) : (b.ll.word s).length ≤ 15 := word_limit b.left s
  have dd (s : Nat) : (b.dd.word s).length ≤ 15 := word_limit b.right s
  cases t with
  | lit v => exact Nat.le_trans (ll _) (by decide)
  | copy d n =>
    obtain ⟨lo,hi,small,big,_⟩ := ok
    obtain ⟨l,lidx,_,_,_⟩ := Band.locate lengths_valid lo (by omega)
    obtain ⟨v,didx,_,_,_⟩ := Band.locate distances_valid small (by omega)
    have maxL : lengths.all (fun b => decide (b.width ≤ 5)) = true := by decide +kernel
    have maxD : offsets.all (fun b => decide (b.width ≤ 13)) = true := by decide +kernel
    have c : l.width ≤ 5 := of_decide_eq_true
      (List.all_eq_true.mp maxL _ (List.mem_of_getElem? lidx))
    have e : v.width ≤ 13 := of_decide_eq_true
      (List.all_eq_true.mp maxD _ (List.mem_of_getElem? didx))
    have := ll (lengthSymbol n)
    have := dd (Band.find d offsets)
    simp only [emit,List.length_append,Band.tailBits,Band.selected_at lidx,
      Band.selected_at didx,low_length]
    omega

theorem fields_eq (ok : Ready b.ll b.dd ts) :
    ts.flatMap (fun t => (field (tables b) t).bits) ++ (ending (tables b)).bits =
    body b.ll b.dd ts := by
  induction ts with
  | nil => simp [body,ending_eq]
  | cons t ts ih =>
    obtain ⟨head,tail⟩ := ready_cons.mp ok
    rw [List.flatMap_cons,List.append_assoc,ih tail,field_eq head,Reservoir.bits_ofBits,body]

end RCompress.Deflate.Training
