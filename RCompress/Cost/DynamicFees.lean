import RCompress.Formats.Deflate.TrainedFrames
import RCompress.Algorithms.PriceSpans

namespace RCompress.Deflate.Reprice
open LZ RCompress.Deflate.Dynamic Wire

def code (a : Array Nat) (escape i : Nat) :=
  let w := a[i]?.getD 0
  if w = 0 then escape else w

def matchFee (ls : Array Nat) (escape n : Nat) :=
  code ls escape (lengthSymbol n) + (Band.selected lengths n).width

def offsetFee (ds : Array Nat) (escape d : Nat) :=
  code ds escape (Band.find d offsets) + (Band.selected offsets d).width

def price (ls ds : Array Nat) (escape : Nat) : Bellman.Price
  | .lit b => code ls escape b.toNat
  | .copy d n => matchFee ls escape n + offsetFee ds escape d

def fees (b : Books) := price b.literals.toArray b.distances.toArray

def hard (xs : Bytes) := 15*xs.length+1

def paid (b : Books) (escape : Nat) (ts : List Token) := Bellman.sum (fees b escape) ts

variable {b : Books} {ts : List Token} {t : Token} {i z : Nat} {xs h : Bytes}

theorem active {ws : List Nat} (pos : 0 < PrefixCode.width ws i) :
    code ws.toArray z i = PrefixCode.width ws i := by
  rw [code,List.getElem?_toArray]
  exact ite_eq_right (Nat.ne_of_gt pos)

theorem hit (ws : List Nat) (cheap : code ws.toArray z i < z) :
    0 < PrefixCode.width ws i := by
  rw [code,List.getElem?_toArray] at cheap
  unfold PrefixCode.width
  split at cheap <;> omega

theorem literal_size (b : Books) (i : Nat) : (b.ll.word i).length = PrefixCode.width b.literals i :=
  PrefixCode.book_size ..

theorem distance_size (b : Books) (i : Nat) : (b.dd.word i).length = PrefixCode.width b.distances i :=
  PrefixCode.book_size ..

theorem emits (ok : permitted b.ll b.dd (some t)) (z : Nat) :
    fees b z t = (emit b.ll b.dd (some t)).length := by
  cases t with
  | lit x => exact (active ok).trans (literal_size ..).symm
  | copy d n =>
    obtain ⟨_,_,_,_,yes,also⟩ := ok
    have f : 0 < PrefixCode.width b.literals (lengthSymbol n) := yes
    have e : 0 < PrefixCode.width b.distances (Band.find d offsets) := also
    simp only [fees,price,matchFee,offsetFee,active f,active e,emit,List.length_append,
      Band.tailBits,low_length,literal_size,distance_size,Nat.add_assoc]

theorem payload (ok : Ready b.ll b.dd ts) (z : Nat) :
    (body b.ll b.dd ts).length = paid b z ts + PrefixCode.width b.literals 256 := by
  unfold paid
  induction ts with
  | nil => simp [body,emit,literal_size,Bellman.sum]
  | cons t ts ih =>
    obtain ⟨head,tail⟩ := ready_cons.mp ok
    rw [body,List.length_append,ih tail,Bellman.sum_cons,emits head,Nat.add_assoc]

theorem affordable (ok : Ready b.ll b.dd ts) (z : Nat) : paid b z ts ≤ 48*ts.length := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    obtain ⟨head,tail⟩ := ready_cons.mp ok
    have next := ih tail
    have len := (Training.field_limit head).2
    rw [Training.field_eq head] at len
    change (emit b.ll b.dd (some t)).length ≤ 48 at len
    rw [paid,Bellman.sum_cons,emits head,List.length_cons]
    unfold paid at next
    omega

theorem by_size (ok : permitted b.ll b.dd (some t)) (z : Nat) :
    fees b z t ≤ 15*t.size := by
  have field := (Training.field_limit ok).2
  rw [Training.field_eq ok] at field
  change (emit b.ll b.dd (some t)).length ≤ 48 at field
  rw [emits ok]
  cases t with
  | lit w => exact Training.word_limit b.left _
  | copy d n =>
    have low := ok.1
    by_cases small : n = 3
    · subst n
      obtain ⟨v,idx,_,_,_⟩ := Band.locate distances_valid ok.2.2.1 (by have := ok.2.2.2.1;omega)
      have maxD : offsets.all (fun b => decide (b.width ≤ 13)) = true := by decide +kernel
      have le : v.width ≤ 13 := of_decide_eq_true (List.all_eq_true.mp maxD _ (List.mem_of_getElem? idx))
      have ll : (b.ll.word (lengthSymbol 3)).length ≤ 15 := Training.word_limit b.left _
      have dd : (b.dd.word (Band.find d offsets)).length ≤ 15 := Training.word_limit b.right _
      simp only [emit,List.length_append,Band.tailBits,low_length,Band.selected_at idx]
      change _ + 0 + _ + v.width ≤ 45
      omega
    · change _ ≤ 15*n
      omega

theorem ceiling (ok : Expands limits h ts xs) (can : Ready b.ll b.dd ts) (z : Nat) :
    paid b z ts ≤ 15*xs.length := by
  induction ok with
  | nil => exact Nat.le_refl _
  | cons step _ ih =>
    obtain ⟨head,tail⟩ := ready_cons.mp can
    have le := by_size head z
    have prev := ih tail
    rw [paid,Bellman.sum_cons,List.length_append,step.size]
    unfold paid at prev
    omega

theorem below (ok : Expands limits h ts xs) (can : Ready b.ll b.dd ts) :
    paid b (hard xs) ts < hard xs :=
  Nat.lt_succ_of_le (ceiling ok can _)

theorem permitted_below (valid : permitted fixedLL fixedD (some t))
    (cheap : fees b z t < z) : permitted b.ll b.dd (some t) := by
  cases t with
  | lit x => exact hit b.literals cheap
  | copy d n =>
    obtain ⟨lo,hi,small,big,_⟩ := valid
    simp only [fees,price,matchFee,offsetFee] at cheap
    exact ⟨lo,hi,small,big,hit b.literals (z := z) (by omega),
      hit b.distances (z := z) (by omega)⟩

theorem ready_below (valid : Expands limits h ts xs) (endCode : b.ll.active 256)
    (cheap : paid b z ts < z) : Ready b.ll b.dd ts := by
  refine ⟨endCode,?_⟩
  intro u mem
  apply permitted_below (z := z) ((fixed_ready valid).2 _ mem)
  obtain ⟨before,after,rfl⟩ := List.mem_iff_append.mp mem
  simp only [paid,Bellman.sum,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at cheap
  omega

end RCompress.Deflate.Reprice
