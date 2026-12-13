import RCompress.Formats.Brotli.PhraseEncode

namespace RCompress.Brotli.Encode
open Wire PrefixCode Write.Train

variable {n d : Nat} {events : List Nat} {e : Entry}

theorem uniform_price (pos : 0 < d) (hi : d ≤ 15) (room : n ≤ 2^d)
    (source : Write.Train.Source n events) :
    bill (PrefixCode.learned 15 n events) events ≤ d*events.length := by
  have capacity := Nat.le_trans room (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
  have fit := (Run.Collapse.filled pos hi).1
  have flat i (m : i ∈ events) : width (Run.Collapse.flat d) i = d := by
    simp [Run.Collapse.flat,width,Nat.lt_of_lt_of_le (source.2 _ m) room]
  apply Nat.le_trans (PrefixCode.optimal (by decide : 0 < 15) capacity source.2 fit
    (fun i m => by rw [flat i m];exact pos))
  rw [bill,List.map_congr_left flat,List.map_const',List.sum_replicate_nat,Nat.mul_comm]
  exact Nat.le_refl _

theorem quote_bound (method : Method) (pos : 0 < d) (hi : d ≤ 15) (room : n ≤ 2^d)
    (source : Write.Train.Source n events) (hit : learn method n events = some e) :
    e.total ≤ 38+4*n + d*events.length := by
  have size : n ≤ 32768 := Nat.le_trans room (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
  obtain ⟨q,found,rated,use⟩ := pure_ok size source
  obtain ⟨b,cheapest,sends,low,limit⟩ := build_ok (by decide : 0 < 15) size (Nat.le_refl _) source
  rw [use] at cheapest;cases cheapest
  have lower := uniform_price pos hi room source
  have cap : price q.book events ≤ 38+4*n+d*events.length :=
    Nat.add_le_add limit (Nat.le_trans low lower)
  cases method with
  | payload =>
    rw [learn,found] at hit;cases hit
    rwa [rated.correct]
  | sweep =>
    obtain ⟨winner,ok,_,best,_⟩ := Write.Train.found size source
    rw [learn,ok] at hit;cases hit
    exact Nat.le_trans (best _ use) cap

theorem inserts_fit (n : Nat) (hi : n < 16799810) :
    (Band.tailBits inserts n).length ≤ n := by
  have all : inserts.all (fun b => b.width ≤ b.base) = true := by decide +kernel
  obtain ⟨b,m,base,_,_⟩ := Band.locate inserts_ok (Nat.zero_le n) hi
  rw [Band.tailBits,Band.selected_at m,low_length]
  exact Nat.le_trans (of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_of_getElem? m))) base

theorem copies_fit (n : Nat) (lo : 2 ≤ n) (hi : n < 16779334) :
    (Band.tailBits copies n).length ≤ n-2 ∧ (Band.tailBits copies n).length ≤ 24 := by
  have all : copies.all (fun b => b.width ≤ b.base-2 ∧ b.width ≤ 24) = true := by decide +kernel
  obtain ⟨b,m,base,_,_⟩ := Band.locate copies_ok lo hi
  have := of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_of_getElem? m))
  rw [Band.tailBits,Band.selected_at m,low_length];omega

variable {p : Distances} {r t : Recent} {part : Phrase} {packet : Packet}
  {qs : List Packet} {ps : List Phrase}

def charge (p : Distances) (q : Packet) :=
  8*q.literals.length + 10 + (if q.distance.isSome then 10 else 0) + extras p q

def residue (part : Phrase) :=
  match part with
  | .tail _ => 34
  | _ => 0

theorem packet_bound (normal : p.large = false) (ok : Spells p r part packet t) :
    charge p packet ≤ 22*part.size + residue part := by
  obtain ⟨a,b,c,_⟩ := ok.valid
  have left := inserts_fit _ a
  obtain ⟨right,limit⟩ := copies_fit _ b c
  cases ok with
  | @tail xs n hide good =>
    cases hide <;>
      simp only [charge,Packet.distance,extras,tailOf,List.length_append,Packet.command,↓reduceIte,
        Bool.false_eq_true,Phrase.size,residue,Option.isSome_none] at * <;> omega
  | @back xs d n hide index good legal reuse =>
    have bound : p.bits index.code ≤ 24 := by simpa [Distances.cap,normal] using p.bit_limit legal.1
    cases hide <;>
      simp only [charge,Packet.distance,extras,tailOf,List.length_append,Packet.command,↓reduceIte,
        Bool.false_eq_true,Phrase.size,residue,Option.isSome_none,Option.isSome_some] at * <;> omega

end RCompress.Brotli.Encode
