import RCompress.Formats.Deflate.Piece

namespace RCompress.Deflate.Split
open LZ Wire

def introBits (last : Bool) (phase n : Nat) :=
  last :: false :: false ::
    (List.replicate (padding (phase+3)) false ++ low 16 n ++ low 16 (65535-n))

def lead (s : Writer) (last : Bool) (n : Nat) :=
  Writer.push 64 s (Reservoir.ofBits (introBits last s.phase n))

def plain (s : Writer) (last : Bool) (xs : Bytes) : Writer :=
  {buffer := (lead s last xs.length).drain.buffer ++ xs.toArray}

def fixed (s : Writer) (last : Bool) (ts : List Token) :=
  let header := Reservoir.ofBits [last,true,false]
  Writer.push 64 (Packed.part 64 (Writer.push 64 s header) ts) Packed.endCode

def put (s : Writer) (last : Bool) : Piece → Writer
  | .plain xs => plain s last xs
  | .fixed ts => fixed s last ts
  | .dynamic b header ts => Training.append 64 s b (last :: false :: true :: header) ts

variable {s : Writer} {h xs : Bytes} {p : Piece} {ts : List Token}

theorem plain_head (ok : s.Valid) (last : Bool) (n : Nat) :
    Writer.Limited 64 (lead s last n) ∧ (lead s last n).phase = 0 ∧
    (lead s last n).bits = s.bits ++ introBits last s.phase n := by
  have valid := Reservoir.ofBits_valid (introBits last s.phase n)
  obtain ⟨safe,eq⟩ := Writer.push_ok (w := 64) ok valid
  rw [Reservoir.bits_ofBits] at eq
  have bound : (Reservoir.ofBits (introBits last s.phase n)).size + 7 ≤ 64 := by
    simp [Reservoir.ofBits,introBits,padding];omega
  refine ⟨⟨safe,Writer.push_size ok bound⟩,?_,eq⟩
  rw [lead,Writer.push_phase ok valid]
  simp [Reservoir.ofBits,introBits,padding];omega

theorem plain_eq (ok : s.Valid) (last : Bool) (xs : Bytes) :
    Writer.Limited 64 (plain s last xs) ∧
    (plain s last xs).bits = s.bits ++ bits s.bits.length last (.plain xs) := by
  obtain ⟨safe,phase,eq⟩ := plain_head ok last xs.length
  obtain ⟨_,drain,small,_⟩ := Writer.drained safe.1
  have zero := small.trans phase
  have full : unpack (lead s last xs.length).drain.buffer.toList =
      s.bits ++ introBits last s.phase xs.length := by
    have out := drain.trans eq
    simpa only [Writer.bits,Reservoir.bits,zero,low,List.append_nil] using out
  have pad : padding (s.phase+3) = padding (s.bits.length+3) := by
    rw [← Writer.invariant,padding,padding];omega
  refine ⟨⟨Writer.initial,by change 0 ≤ 64;decide⟩,?_⟩
  simp only [plain,Writer.bits,Array.toList_append,unpack_append,
    Reservoir.bits,low,List.append_nil,full]
  simp [bits,Stored.write,introBits,pad,Writer.bits,Reservoir.bits,List.append_assoc]

theorem fixed_eq (ok : s.Valid) (last : Bool) (live : Ready fixedLL fixedD ts) :
    Writer.Limited 64 (fixed s last ts) ∧
    (fixed s last ts).bits = s.bits ++ bits s.bits.length last (.fixed ts) := by
  have valid := Reservoir.ofBits_valid [last,true,false]
  obtain ⟨safe,start⟩ := Writer.push_ok (w := 64) ok valid
  obtain ⟨mid,items⟩ := Writer.feed_ok (limit := 64) (encode := Packed.token) (xs := ts)
    safe (fun t mem => Packed.token_safe (live.2 t mem))
  have endCode : Packed.endCode.Valid := by rw [Packed.end_eq];exact Reservoir.ofBits_valid _
  have bound : Packed.endCode.size + 7 ≤ 64 := by rw [Packed.end_eq];change 7+7 ≤ 64;decide
  obtain ⟨done,all⟩ := Writer.push_ok (w := 64) mid endCode
  have initial := Writer.push_size (w := 64) (r := Reservoir.ofBits [last,true,false]) ok
    (by change 3+7 ≤ 64;decide)
  have room := Writer.fit_all ⟨safe,initial⟩ (Packed.legal_fields live (by decide : 38 ≤ 64))
  simp only [fixed,Packed.part]
  have fit := Writer.push_size room.1 bound
  refine ⟨⟨done,fit⟩,?_⟩
  rw [items,start,Reservoir.bits_ofBits,List.append_assoc,List.append_assoc,
    Packed.flattened live] at all
  exact all

theorem put_eq (ok : Writer.Limited 64 s) (last : Bool) (legal : Valid h xs p) :
    Writer.Limited 64 (put s last p) ∧
    (put s last p).bits = s.bits ++ bits s.bits.length last p := by
  cases p with
  | plain out => exact plain_eq ok.1 last out
  | fixed ts => exact fixed_eq ok.1 last (fixed_ready legal)
  | dynamic book header ts =>
    have ready : Ready book.ll book.dd ts := legal.2.2
    exact ⟨Training.append_bound _ (by decide) ok ready,(Training.append_eq _ _ ok.1 ready).2⟩

end RCompress.Deflate.Split
