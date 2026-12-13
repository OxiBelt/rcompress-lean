import RCompress.Formats.Deflate.TrainedFields

namespace RCompress.Deflate.Training
open LZ Wire RCompress.Deflate.Dynamic

def flag (x : Bool) := Reservoir.ofBits [x]

def append (capacity : Nat) (s : Writer) (b : Books) (lead : Bits) (ts : List Token) :=
  let dict := tables b
  let start := Writer.feed capacity flag s lead
  let endAt := Writer.feed capacity (field dict) start ts
  Writer.push capacity endAt (ending dict)

def bits (ts : List Token) (last : Bool) :=
  let b := train ts
  last :: false :: true :: (header b ++ body b.ll b.dd ts)

def writeBlock (ts : List Token) (last : Bool) (s : Writer) :=
  let b := train ts
  append 64 s b (last :: false :: true :: header b) ts

def raw (ts : List Token) := (writeBlock ts true {}).finish

variable {s : Writer} {b : Books} {ts : List Token} {h xs : Bytes} {capacity : Nat}

theorem append_eq (capacity : Nat) (lead : Bits) (valid : s.Valid) (ok : Ready b.ll b.dd ts) :
    let next := append capacity s b lead ts
    next.Valid ∧ next.bits = s.bits ++ (lead ++ body b.ll b.dd ts) := by
  obtain ⟨start,first⟩ := Writer.feed_ok (limit := capacity) (xs := lead) (encode := flag)
    valid (fun _ _ => Reservoir.ofBits_valid _)
  have flatten : lead.flatMap (fun x => (flag x).bits) = lead := by simp [flag]
  obtain ⟨endAt,rest⟩ := Writer.feed_ok (limit := capacity) (xs := ts) (encode := field (tables b))
    start (fun _ h => (field_limit (ok.2 _ h)).1)
  have endCode : (ending (tables b)).Valid := by rw [ending_eq];exact Reservoir.ofBits_valid _
  obtain ⟨safe,done⟩ := Writer.push_ok (w := capacity) endAt endCode
  rw [rest,first,flatten,List.append_assoc,List.append_assoc,fields_eq ok] at done
  exact ⟨safe,done⟩

theorem append_bound (lead : Bits) (space : 55 ≤ capacity)
    (initial : Writer.Limited capacity s) (ok : Ready b.ll b.dd ts) :
    Writer.Limited capacity (append capacity s b lead ts) := by
  have start := Writer.fit_all (encode := flag) (xs := lead) initial (fun _ _ =>
    ⟨Reservoir.ofBits_valid _,by change 1+7 ≤ capacity;omega⟩)
  have mid := Writer.fit_all (encode := field (tables b)) (xs := ts) start (by
    intro t mem
    obtain ⟨valid,small⟩ := field_limit (ok.2 t mem)
    exact ⟨valid,by omega⟩)
  have len : (ending (tables b)).size ≤ 15 := by
    rw [ending_eq];exact word_limit b.left 256
  exact ⟨(append_eq capacity lead initial.1 ok).1,Writer.push_size mid.1 (by omega)⟩

theorem write_bits (valid : s.Valid) (ok : Expands limits h ts xs) (last : Bool) :
    (writeBlock ts last s).Valid ∧ (writeBlock ts last s).bits = s.bits ++ bits ts last :=
  append_eq _ _ valid (trained ok)

theorem block (ok : Expands limits h ts xs) (last : Bool) (pos : Nat) :
    Block .complete 32768 pos h last xs (bits ts last) :=
  .dynamic (header_ok ts) ⟨ts,body_encoding.mpr ⟨trained ok,rfl⟩,ok⟩

theorem raw_eq (ok : Expands limits h ts xs) : raw ts = pack (bits ts true) := by
  obtain ⟨valid,complete⟩ := write_bits Writer.initial ok true
  rw [raw,Writer.finish_eq valid,complete]
  rfl

theorem stream (ok : Expands limits h ts xs) : Stream .complete 32768 h xs (raw ts) := by
  rw [raw_eq ok]
  exact (StreamBits.last (block ok true 0)).pack

theorem roundtrip (ok : Expands limits [] ts xs) {k : Nat} (fit : xs.length ≤ k) :
    inflate k (raw ts) = some xs :=
  inflate_iff.mpr ⟨fit,stream ok⟩

theorem raw_size (ok : Expands limits h ts xs) :
    (raw ts).length = ((header (train ts)).length + (body (train ts).ll (train ts).dd ts).length + 10)/8 := by
  rw [raw_eq ok,pack_length]
  simp only [bits,List.length_cons,List.length_append]

end RCompress.Deflate.Training
