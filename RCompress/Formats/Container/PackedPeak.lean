import RCompress.Formats.Container.BodyPeak

namespace RCompress.Wire.Occupancy
open Varint.Stream

/-- A length reader has a fixed charge during continuation digits.
    The host chooses how to interpret the completed field. -/
structure LengthGate {σ α : Type} (host : Consumer σ α) (cost : σ → Nat)
    (start : σ) (hold : Word.Reg → σ) (finish : Result → Option σ) : Prop where
  entry : ∀ b, host.step start b = host.step (hold 1) b
  stable : ∀ r, cost (hold r) = cost start
  high : ∀ {xs : Bytes} {b : UInt8}, Pending xs → 128 ≤ b.toNat → xs.length+1 < 9 →
    host.step (hold (Word.save xs)) b = some (hold (Word.save (xs++[b])))
  low : ∀ {xs : Bytes} {b : UInt8}, Pending xs → b.toNat < 128 →
    host.step (hold (Word.save xs)) b = finish (Varint.Stream.value xs b.toNat,xs++[b])

namespace LengthGate

variable {σ α : Type} {host : Consumer σ α} {cost : σ → Nat}
    {start : σ} {hold : Word.Reg → σ} {finish : Result → Option σ}
    (gate : LengthGate host cost start hold finish)
include gate

theorem initial (xs : Bytes) :
    before host cost start xs = before host cost (hold 1) xs := by
  cases xs with
  | nil => rfl
  | cons b bs => rw [before,before,gate.entry,gate.stable]

theorem prefixes {a xs : Bytes} (pending : Pending a) (high : High xs)
    (short : a.length+xs.length < 9) :
    host.offer (hold (Word.save a)) xs = some (hold (Word.save (a++xs))) ∧
      before host cost (hold (Word.save a)) xs ≤ cost start := by
  induction xs generalizing a with
  | nil => rw [List.append_nil];exact ⟨rfl,Nat.zero_le _⟩
  | cons x xs ih =>
    obtain ⟨h,hs⟩ := List.forall_mem_cons.mp high
    rw [List.length_cons] at short
    have len : (a++[x]).length = a.length+1 := by simp
    have ⟨rest,bill⟩ := ih (a := a++[x]) ⟨more pending.1 h,by omega⟩ hs (by omega)
    rw [head,before,gate.high pending h (by omega),gate.stable,Option.bind_some]
    rw [List.append_assoc,List.singleton_append] at rest
    exact ⟨rest,Nat.max_le.mpr ⟨Nat.le_refl _,bill⟩⟩

theorem lastByte {xs : Bytes} {b : UInt8} (pending : Pending xs) (lo : b.toNat < 128)
    (body : Bytes) (extra : Nat) (empty : body = [] → extra = 0)
    (ready : body ≠ [] → ∃ s, finish (Varint.Stream.value xs b.toNat,xs++[b]) = some s ∧
      before host cost s body = extra) :
    before host cost (hold (Word.save xs)) (b::body) = max (cost start) extra := by
  by_cases h : body = []
  · rw [h,last,gate.stable,empty h,Nat.max_zero]
  · obtain ⟨s,done,eq⟩ := ready h
    rw [before,gate.low pending lo,done]
    simp only [gate.stable,eq]

theorem field {xs : Bytes} {n : Nat} (word : Varint.field.accepts n xs)
    (body : Bytes) (extra : Nat) (empty : body = [] → extra = 0)
    (ready : body ≠ [] → ∃ s, finish (n,xs) = some s ∧ before host cost s body = extra) :
    before host cost start (xs++body) = max (cost start) extra := by
  obtain ⟨⟨⟨a,ok⟩,⟨b,small⟩⟩,eq⟩ := Terminal.represent word
  simp only [Terminal.output] at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have low : (UInt8.ofNat b).toNat = b := by
    rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  rw [← low] at ready
  simp only [UInt8.ofNat_toNat] at ready
  have ⟨run,cap⟩ := gate.prefixes start_ok ok.1 (by simpa using ok.2)
  change host.offer (hold 1) a = some (hold (Word.save a)) at run
  change before host cost (hold 1) a ≤ cost start at cap
  rw [gate.initial,List.append_assoc,add _ _ run,List.singleton_append,
    gate.lastByte ok (by omega) body extra empty ready]
  omega

end LengthGate
end RCompress.Wire.Occupancy

namespace RCompress.Container.Stream.Pressure
open Wire Route Varint.Stream

variable (p : Policy) (s : Brotli.Standard) (k cap : Nat) (u : Position)

def done (x : Result) := Packed.place p s k cap u (Terminal.encode x.2.length x.1)

theorem gate : Occupancy.LengthGate (Packed.consumer p s k cap) packed
    (.boundary u) (.length u) (done p s k cap u) := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro xs b ok high len
    change Packed.place _ _ _ _ _ (Relay.transfer (Word.save xs) b) = _
    rw [(Relay.move ok b).1,Varint.Stream.step,ite_eq_right (by omega),ite_eq_left len,Relay.pack]
    obtain ⟨nz,h,pos⟩ := Relay.hot (Word.save (xs++[b]))
    rw [Packed.place,ite_eq_right nz,ite_eq_left h,pos]
  · intro xs b ok low
    change Packed.place _ _ _ _ _ (Relay.transfer (Word.save xs) b) = _
    rw [(Relay.move ok b).1,Varint.Stream.step,ite_eq_left low]
    rfl

theorem field {field body : Bytes} {n : Nat} (word : Varint.field.accepts n field)
    (size : body.length = n) (safe : n ≤ cap) :
    Occupancy.before (Packed.consumer p s k cap) packed (.boundary u) (field++body) =
      max (owed u) (Occupancy.before reader active (.initial u.1 u.2.1.pending) body) := by
  apply (gate p s k cap u).field word
  · intro h;rw [h];rfl
  · intro h
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by
      rw [← size];exact Nat.ne_of_gt (List.length_pos_iff.mpr h))
    have ⟨nz,notPending⟩ := Relay.cold (Terminal.admitted word)
    let code := Terminal.encode field.length (m+1)
    refine ⟨carry u.1 (detach u.2.1) u.2.2 code m (.initial u.1 u.2.1.pending),?_,?_⟩
    · simp only [done,Packed.place,ite_eq_right nz,notPending,
        Terminal.remove word.2 word.1.bounds.2,↓reduceIte,safe]
      rfl
    · exact (enclosed ..).same _ _ _ (Nat.le_of_eq size)

theorem peak {v : Position} {c : Chunk} {xs : Bytes}
    (word : c.Word xs) (fit : c.payloadSize ≤ cap)
    (run : advance (Extraction.driver p s k).push u c = some v)
    (sent : (Packed.consumer p s k cap).offer (.boundary u) xs = some (.boundary v)) :
    Occupancy.peak (Packed.consumer p s k cap) packed (.boundary u) xs =
      localPeak (owed u) (owed v) c := by
  rw [Occupancy.endpoint _ _ sent]
  obtain ⟨len,body,ok,size,rfl⟩ := word
  rw [field p s k cap u len size fit,Nat.max_assoc]
  exact exact (control run) ok size

end RCompress.Container.Stream.Pressure

namespace RCompress.Container.Stream.Pressure
open Wire Route

variable {p : Policy} {s : Brotli.Standard} {k cap : Nat} {u v : Position} {c : Chunk} {xs : Bytes}

theorem one (word : c.Word xs) (fit : c.payloadSize ≤ cap)
    (run : advance (Extraction.driver p s k).push u c = some v) :
    send cap (Extraction.driver p s k).push u.1 u.2 xs = some v := by
  obtain ⟨t,push,rfl⟩ := Option.map_eq_some_iff.mp run
  have seq : ByteGrammar.Sequence Chunk.parser [c] xs := by
    simpa only [List.append_nil] using ByteGrammar.Sequence.cons
      (Chunk.parser_iff.mpr word) (.nil (p := Chunk.parser))
  exact send_iff.mpr ⟨by rw [word.length],_,seq,
    fun ch h => by rw [List.mem_singleton.mp h];exact fit,
    by simp [locate,push]⟩

theorem complete (word : c.Word xs) (fit : c.payloadSize ≤ cap)
    (run : advance (Extraction.driver p s k).push u c = some v) :
    (Packed.consumer p s k cap).offer (.boundary u) xs = some (.boundary v) ∧
    Occupancy.peak (Packed.consumer p s k cap) packed (.boundary u) xs =
      localPeak (owed u) (owed v) c := by
  have done := one word fit run
  rw [← Packed.finish,Consumer.finish] at done
  obtain ⟨r,trace,endAt⟩ := Option.bind_eq_some_iff.mp done
  cases r with
  | boundary z =>
    cases endAt
    exact ⟨trace,peak p s k cap u word fit run trace⟩
  | _ => contradiction

end RCompress.Container.Stream.Pressure
