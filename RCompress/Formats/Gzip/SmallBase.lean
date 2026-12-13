import RCompress.Formats.Gzip.SkipRelay

namespace RCompress.Gzip.Skip.Compact
open Wire

def initial (flags : UInt8) : Info :=
  ⟨flags,fold (if flags.toNat.testBit 1 then some CRC.init else none) [31,139,8,flags]⟩

def fixedFour := Scanner.fixed 4 fun bytes =>
  match bytes with
  | [a,b,c,d] => if a = 31 ∧ b = 139 ∧ c = 8 ∧ d.toNat < 32 then some (initial d) else none
  | _ => none

def remaining : Relay (Fin 6 × Info) Info Info where
  enter x := Scanner.pending 6 x (by decide)
  next s b := Scanner.pending s.1.val (bump s.2 b) (Nat.le_of_lt s.1.isLt)

def leader := (Relay.fromScanner fixedFour).seq remaining

variable {xs rest : Bytes} {x : Info}

theorem four :
    fixedFour.read xs = some (x,rest) ↔
      ∃ d : UInt8, d.toNat < 32 ∧ x = initial d ∧ xs = [31,139,8,d]++rest := by
  rw [fixedFour,Scanner.fixed_iff]
  constructor
  · rintro ⟨pre,_,hit,rfl⟩
    split at hit
    next a b c d =>
      split at hit
      next good =>
        obtain ⟨rfl,rfl,rfl,ok⟩ := good
        cases hit;exact ⟨_,ok,rfl,rfl⟩
      next => contradiction
    next => contradiction
  · rintro ⟨d,lt,rfl,rfl⟩
    exact ⟨[31,139,8,d],rfl,by simp [lt],rfl⟩

theorem length_six {bytes : Bytes} (len : bytes.length = 6) :
    ∃ t f os, t < 2^32 ∧ bytes = little 4 t ++ [f,os] := by
  have four : (bytes.take 4).length = 4 := by rw [List.length_take,len];rfl
  have field : LEField 4 (value (unpack (bytes.take 4))) (bytes.take 4) := ⟨four,rfl⟩
  obtain ⟨cap,eq⟩ := leField_iff.mp field
  have tail : (bytes.drop 4).length = 2 := by rw [List.length_drop,len]
  obtain ⟨f,os,rest⟩ : ∃ f os, bytes.drop 4 = [f,os] := by
    generalize he : bytes.drop 4 = vs at tail ⊢
    cases vs with
    | nil => simp at tail
    | cons f ys =>
      cases ys with
      | nil => simp at tail
      | cons os zs => simp at tail;subst zs;exact ⟨f,os,rfl⟩
  exact ⟨_,f,os,cap,by rw [← rest,← eq,List.take_append_drop]⟩

theorem tags (b : Base) :
    (little 4 b.time ++ [b.extraFlags,b.os]).foldl bump (initial b.flags) = init b := by
  rw [bump_eq,init,Base.bytes,List.append_assoc]
  conv => rhs;arg 2;rw [append]
  rfl

theorem leader_ok : leader.read () xs = some (x,rest) ↔ base.read xs = some (x,rest) := by
  have entry : (Relay.fromScanner fixedFour).read () = fixedFour.read := rfl
  have restEq (v : Info) : remaining.read v =
      (Scanner.counted bump 6 v (Nat.le_refl _)).read := rfl
  rw [leader,Relay.read_iff,base_ok]
  constructor
  · rintro ⟨v,tail,lead,more⟩
    rw [entry,four] at lead
    obtain ⟨flags,valid,rfl,rfl⟩ := lead
    rw [restEq,Scanner.count_iff] at more
    obtain ⟨data,len,rfl,rfl⟩ := more
    obtain ⟨time,xfl,os,fit,rfl⟩ := length_six len
    exact ⟨⟨flags,time,xfl,os⟩,⟨valid,fit⟩,by simp [Base.bytes],tags ⟨flags,time,xfl,os⟩⟩
  · rintro ⟨b,ok,rfl,rfl⟩
    let restBytes := little 4 b.time ++ [b.extraFlags,b.os]
    refine ⟨initial b.flags,restBytes++rest,?_,?_⟩
    · rw [entry,four];exact ⟨b.flags,ok.1,rfl,by simp [Base.bytes,restBytes]⟩
    · rw [restEq,Scanner.count_iff]
      exact ⟨restBytes,by simp [restBytes],(tags b).symm,rfl⟩

end RCompress.Gzip.Skip.Compact
