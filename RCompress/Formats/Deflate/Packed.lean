import RCompress.Formats.Deflate.Fields
import RCompress.Formats.Deflate.Encode
import RCompress.Cost.IndexedBill

namespace RCompress.Deflate.Packed
open Wire LZ

def begin : Writer := ⟨#[],⟨3,3⟩⟩

def part (capacity : Nat) (w : Writer) (xs : List Token) := Writer.feed capacity token w xs

def close (capacity : Nat) (w : Writer) := (Writer.push capacity w endCode).finish

def block (capacity : Nat) (ts : List Token) := close capacity (part capacity begin ts)

theorem start_ok : begin.Valid := by change 3 < 2^3;decide

theorem segments (w : Nat) (s : Writer) (xs ys : List Token) :
    part w s (xs ++ ys) = part w (part w s xs) ys := Writer.feed_append ..

variable {h xs : Bytes} {ts : List Token} {w : Nat}

theorem flattened (ok : Ready fixedLL fixedD ts) :
    ts.flatMap (fun t => (token t).bits) ++ endCode.bits = body fixedLL fixedD ts := by
  induction ts with
  | nil => simp [body,end_eq]
  | cons t ts ih =>
    obtain ⟨first,rest⟩ := ready_cons.mp ok
    rw [List.flatMap_cons,List.append_assoc,ih rest,token_eq first,Reservoir.bits_ofBits,body]

theorem equal (capacity : Nat) (ok : Ready fixedLL fixedD ts) :
    block capacity ts = serializeFixed ts := by
  obtain ⟨safe,full⟩ := Writer.feed_ok (limit := capacity) (encode := token) (xs := ts) start_ok
    (fun t mem => token_safe (ok.2 t mem))
  have terminal : endCode.Valid := by rw [end_eq];exact Reservoir.ofBits_valid _
  obtain ⟨out,bits⟩ := Writer.push_ok (w := capacity) safe terminal
  rw [block,close,part,Writer.finish_eq out,bits,full,List.append_assoc,flattened ok]
  rfl

theorem legal_fields (ok : Ready fixedLL fixedD ts) (width : 38 ≤ w) :
    ∀ t ∈ ts, Writer.Legal w token t := by
  intro t mem
  have legal := ok.2 t mem
  have := (token_bits legal).2
  exact ⟨token_safe legal,by omega⟩

theorem bounded (ok : Ready fixedLL fixedD ts) (width : 38 ≤ w) :
    let final := Writer.push w (part w begin ts) endCode
    final.pending.data < 2^w ∧ final.pending.size ≤ w := by
  have safe := Writer.fit_all (show Writer.Limited w begin from
    ⟨start_ok,show 3 ≤ w by omega⟩) (legal_fields ok width)
  have terminal : endCode.Valid := by rw [end_eq];exact Reservoir.ofBits_valid _
  have space : endCode.size+7 ≤ w := by rw [end_eq];change 7+7 ≤ w;omega
  exact ⟨Writer.push_width safe.1 terminal space,Writer.push_size safe.1 space⟩

theorem wire (capacity : Nat) (ok : Expands limits h ts xs) (rule : Dynamic.Rule) :
    Stream rule 32768 h xs (block capacity ts) := by
  rw [equal _ (fixed_ready ok)]
  exact (StreamBits.last (fixed_block ok rule true 0)).pack

theorem roundtrip (ok : Expands limits [] ts xs) {k : Nat} (fit : xs.length ≤ k) :
    inflate k (block 64 ts) = some xs := inflate_iff.mpr ⟨fit,wire _ ok _⟩

theorem size (capacity : Nat) (ok : Ready fixedLL fixedD ts) :
    (block capacity ts).length = ((tallyCost (directCharge fixedPrice 16) ts).bits + 17)/8 := by
  rw [equal _ ok,serialized_size,tallyCost_eq,fixedBits]
  have eq : (bill (directCharge fixedPrice 1) ts).bits =
      (bill (directCharge fixedPrice 16) ts).bits := by
    clear ok
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [bill,Cost.thenDo,ih]
      cases t <;> rfl
  rw [eq]

def indexed (slots depth : Nat) (h xs : Bytes) :=
  block 64 (Graph.encode limits slots depth h xs)

theorem indexed_valid (slots depth : Nat) (h xs : Bytes) (rule : Dynamic.Rule) :
    Stream rule 32768 h xs (indexed slots depth h xs) :=
  wire _ (Graph.encode_spec ..) _

theorem indexed_roundtrip (slots depth : Nat) {k : Nat} (fit : xs.length ≤ k) :
    inflate k (indexed slots depth [] xs) = some xs :=
  roundtrip (Graph.encode_spec ..) fit

end RCompress.Deflate.Packed
