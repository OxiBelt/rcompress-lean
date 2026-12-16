import RCompress.Formats.Zstd.Huffman.Reduction.StaticAdmission

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

def fee (log head : Nat) (usesZero : Bool) (i : Nat) (result : Option Cursor) : Option Nat :=
  if i = 0 ∨ usesZero then do
    let c ← result
    let n := head + ((log+log+c.bill)/8+1)
    if n < 128 then some (1+n) else none
  else none

def row : Method → List (Option Nat)
  | .plain => (List.range 241).map (fun i => if i ≤ 113 then some (1+(i+16)/2) else none)
  | .normalized d =>
    if admits d then
      let bank := prepare (machine d) 2
      let header := d.bytes.length
      let zeroLive := decide (0 < massAt d.weights 0)
      (sweep bank).mapIdx (fee d.log header zeroLive)
    else List.replicate 241 none

theorem row_size (p : Method) : (row p).length = 241 := by
  cases p with
  | plain => simp [row]
  | normalized d =>
    rw [row]
    split
    · rw [List.length_mapIdx,sweep,extend_size]
    · rw [List.length_replicate]

theorem atOrigin (p : Method) (a : Pairs.Origin) :
    (row p)[a.val]? = some (p.price (Pairs.weights a)) := by
  cases p with
  | plain =>
    rw [row,List.getElem?_map,List.getElem?_range a.isLt,Option.map_some,Method.price]
    simp only [plain,bytesDirect,Pairs.explicit_count]
  | normalized d =>
    by_cases accepted : admits d
    · rw [row,ite_eq_left accepted,List.getElem?_mapIdx,sweep_at,Option.map_some]
      simp only [
        Method.price,quote,reuse,accepted,true_and,fee,decide_eq_true_eq,payloadPrice,
        prepared]
      split
      next yes =>
        cases forecast (machine d).index (Pairs.weights a) <;> rfl
      next => rfl
    · rw [row,ite_eq_right accepted,List.getElem?_replicate_of_lt a.isLt]
      simp only [Method.price,quote,reuse,accepted,false_and,↓reduceIte]

end RCompress.Zstd.Huffman.Reduction
