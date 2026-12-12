import RCompress.Algorithms.DeflateBands
import RCompress.Pipeline.WriterFold
import RCompress.Formats.Deflate.Single

namespace RCompress.Deflate.Packed
open Wire LZ

/-- Tables hold reversed Huffman numerals and their counts.
    Extra bits are already in the required low-first order. -/
def table (count : Nat) (f : Nat → Bits) :=
  ((List.range count).map (fun i => Reservoir.ofBits (f i))).toArray

def literalTable := table 288 fixedWord
def distanceTable := table 30 (high 5)

def code (t : Array Reservoir) (i : Nat) := t[i]?.getD ⟨0,0⟩

theorem code_eq {i count : Nat} (f : Nat → Bits) (lt : i < count) :
    code (table count f) i = Reservoir.ofBits (f i) := by
  rw [code,table,List.getElem?_toArray,List.getElem?_map,List.getElem?_range lt]
  rfl

theorem table_size : literalTable.size + distanceTable.size = 318 := by
  simp [literalTable,distanceTable,table]

def appendCode (t : Array Reservoir) (base : Nat) (x : Arithmetic.Code) :=
  (code t (base+x.symbol)).join ⟨x.extra,x.width⟩

def token : Token → Reservoir
  | .lit b => code literalTable b.toNat
  | .copy d n =>
    (appendCode literalTable 257 (Arithmetic.length n)).join
      (appendCode distanceTable 0 (Arithmetic.distance d))

def endCode := code literalTable 256

theorem append_eq {i base count : Nat} {bs : List Band} {b : Band} {f : Nat → Bits}
    (hit : bs[Band.find i bs]? = some b) (fits : i-b.base < 2^b.width)
    (valid : base + Band.find i bs < count) :
    appendCode (table count f) base (Arithmetic.Cell bs i) =
      Reservoir.ofBits (f (base+Band.find i bs) ++ Band.tailBits bs i) := by
  have eq : Reservoir.ofBits (low b.width (i-b.base)) = ⟨i-b.base,b.width⟩ := by
    rw [Reservoir.ofBits,value_low fits,low_length]
  simp only [Arithmetic.Cell,appendCode,Band.tailBits,Band.selected_at hit,code_eq f valid,
    Reservoir.ofBits_append,eq]

theorem length_eq {n : Nat} (lo : 3 ≤ n) (hi : n ≤ 258) :
    appendCode literalTable 257 (Arithmetic.length n) =
      Reservoir.ofBits (fixedWord (lengthSymbol n) ++ Band.tailBits lengths n) := by
  obtain ⟨_,idx,_,_,fits⟩ := Band.locate lengths_valid lo (by omega)
  have bound := length_range lo hi
  rw [Arithmetic.length_eq lo hi]
  exact append_eq idx fits (by change lengthSymbol n < 288;omega)

theorem distance_eq {d : Nat} (lo : 1 ≤ d) (hi : d ≤ 32768) :
    appendCode distanceTable 0 (Arithmetic.distance d) =
      Reservoir.ofBits (high 5 (Band.find d offsets) ++ Band.tailBits offsets d) := by
  obtain ⟨_,idx,_,_,fits⟩ := Band.locate distances_valid lo (by omega)
  rw [Arithmetic.distance_eq lo hi]
  have bound := distance_range lo hi
  simpa only [distanceTable,Nat.zero_add] using
    (append_eq (f := high 5) (base := 0) (count := 30) idx fits (by omega))

theorem token_eq {t : Token} (legal : permitted fixedLL fixedD (some t)) :
    token t = Reservoir.ofBits (emit fixedLL fixedD (some t)) := by
  cases t with
  | lit b =>
    have lt := b.toNat_lt
    exact code_eq fixedWord (by omega : b.toNat < 288)
  | copy d n =>
    obtain ⟨lo,hi,small,big,_⟩ := legal
    rw [token,length_eq lo hi,distance_eq small big,← Reservoir.ofBits_append]
    simp only [emit,fixedLL,fixedD,uniform,List.append_assoc]

theorem end_eq : endCode = Reservoir.ofBits (emit fixedLL fixedD none) :=
  code_eq _ (by decide : 256 < 288)

theorem token_bits {t : Token} (legal : permitted fixedLL fixedD (some t)) :
    (token t).size = fixedPrice t ∧ (token t).size ≤ 31 := by
  rw [token_eq legal]
  cases t with
  | lit b =>
    change (fixedWord _).length = _ ∧ (fixedWord _).length ≤ _
    simp only [fixedWord,high_length,fixedPrice,symbolWidth,true_and]
    split <;> (repeat' first | omega | split)
  | copy d n =>
    obtain ⟨lo,hi,small,big,_⟩ := legal
    obtain ⟨lb,lidx,_,_,_⟩ := Band.locate lengths_valid lo (by omega)
    obtain ⟨db,didx,_,_,_⟩ := Band.locate distances_valid small (by omega)
    have maxL : lengths.all (fun b => decide (b.width ≤ 5)) = true := by decide +kernel
    have maxD : offsets.all (fun b => decide (b.width ≤ 13)) = true := by decide +kernel
    have l : lb.width ≤ 5 := of_decide_eq_true
      (List.all_eq_true.mp maxL _ (List.mem_of_getElem? lidx))
    have h : db.width ≤ 13 := of_decide_eq_true
      (List.all_eq_true.mp maxD _ (List.mem_of_getElem? didx))
    have code := length_range lo hi
    simp only [emit,Reservoir.ofBits,fixedLL,fixedD,uniform,fixedWord,List.length_append,
      high_length,Band.tailBits,low_length,fixedPrice,Band.selected_at lidx,Band.selected_at didx]
    refine ⟨trivial,?_⟩
    unfold symbolWidth
    split <;> (repeat' first | omega | split)

theorem token_safe {t : Token} (legal : permitted fixedLL fixedD (some t)) :
    (token t).Valid := by rw [token_eq legal];exact Reservoir.ofBits_valid _

end RCompress.Deflate.Packed
