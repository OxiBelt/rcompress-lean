import RCompress.Formats.Gzip.HeaderNumbering

namespace RCompress.Gzip.Resume.Language
open Wire

def Reaches (pre : Bytes) (s : State) := reader.feed reader.start pre = (s,[])

theorem Reaches.thenDo {pre : Bytes} {q r : State} {xs : Bytes} (first : Reaches pre q)
    (visit : reader.feed q xs = (r,[])) : Reaches (pre++xs) r := by
  unfold Reaches at *
  rw [Scanner.resume,first]
  exact visit

theorem Reaches.byte {pre : Bytes} {w : Wait} (hit : Reaches pre (.need w)) (b : UInt8) :
    Reaches (pre++[b]) (tick w b) := hit.thenDo rfl

theorem Reaches.right {pre : Bytes} {q : State} (h : Reaches pre q) (xs : Bytes) :
    Whole (pre++xs) ↔ Ends q xs := by
  rw [← initial,Ends,Scanner.continuation,h];rfl

theorem entered {f : UInt8} (ok : f.toNat < 32) :
    Reaches (opening f) (endOf (beginAt f)) := by
  have head : Reaches [31,139,8] (.need .flags) := rfl
  have seen := head.byte f
  rwa [tick,ite_eq_left ok] at seen

def makeFlag (m : Fin 3) (enabled : Bool) :=
  UInt8.ofNat (4 + 2*enabled.toNat + ([0,8,24][m.val]?).getD 0)

theorem make_spec (m : Fin 3) (check : Bool) :
    (makeFlag m check).toNat < 32 ∧
    (makeFlag m check).toNat.testBit 1 = check ∧ stage (makeFlag m check) = .low m.val := by
  revert m check
  decide +kernel

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language
open Wire

theorem arbitrary (xs : Bytes) (q : Body) (n : Nat) (ok : q.skip = xs.length+n) :
    reader.feed (endOf q) xs =
      (endOf ⟨n,q.stage,advance q.crc xs⟩,[]) := by
  induction xs generalizing q with
  | nil =>
    have eq : q.skip = n := by simpa using ok
    rw [untouched,← eq];rfl
  | cons x xs ih =>
    have nz : q.skip ≠ 0 := by rw [ok,List.length_cons];omega
    have live : ¬q.boundary := fun h => nz h.1
    rw [endOf,ite_eq_right (fun h => live h.1),Scanner.need_cons]
    change reader.feed (tick (.data q) x) xs = _
    rw [tick,ite_eq_right live,Body.next]
    simp only [ite_eq_right nz]
    rw [ih _ (by dsimp;rw [ok,List.length_cons];omega)]
    simp only [← moved,List.singleton_append]

theorem before_length (m : Fin 3) (crc : Bool) (xs : Bytes) (n : Nat)
    (size : xs.length+n = 6) :
    let f := makeFlag m crc
    Reaches (opening f++xs) (endOf ⟨n,.low m,
      if crc then some (CRC.run CRC.init (opening f ++ xs)) else none⟩) := by
  obtain ⟨ok,flag,shape⟩ := make_spec m crc
  have h := (entered ok).thenDo (arbitrary xs (beginAt (makeFlag m crc)) n size.symm)
  cases crc <;> simpa [beginAt,flag,shape,advance,CRC.append] using h

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language
open Wire

def priorBytes (m : Fin 3) (n : Nat) : Stamp → Bytes
  | none => opening (makeFlag m false) ++ List.replicate (6-n) 0
  | some target =>
    let magic := opening (makeFlag m true)
    let trailing : Bytes := List.replicate (2-n) 0
    magic ++ (CRC.Header.bridge magic trailing target ++ trailing)

theorem prior_reach (m : Fin 3) (n : Nat) (s : Stamp)
    (fits : n ≤ 6) (short : s.isSome = true → n ≤ 2) :
    Reaches (priorBytes m n s) (endOf ⟨n,.low m,s⟩) := by
  cases s with
  | none =>
    exact before_length m false (List.replicate (6-n) 0) n
      (by rw [List.length_replicate];omega)
  | some x =>
    let first := opening (makeFlag m true)
    let tail : Bytes := List.replicate (2-n) 0
    let field := CRC.Header.bridge first tail x
    have bound := short rfl
    have size : field.length = 4 := CRC.Header.length ..
    have body := before_length m true (field ++ tail) n
      (by rw [List.length_append,size];unfold tail;rw [List.length_replicate];omega)
    have eq : CRC.run CRC.init (opening (makeFlag m true) ++ (field++tail)) = x := by
      rw [← List.append_assoc];exact CRC.Header.reached ..
    dsimp only at body
    rwa [eq] at body

theorem early_reach (e : Early) :
    Reaches (opening (earlyFlag e.1) ++ e.2.rev) (endOf (fromEarly e)) := by
  obtain ⟨ok,flag,_⟩ := flag_bits e.1
  have path := (entered ok).thenDo
    (arbitrary e.2.rev (beginAt (earlyFlag e.1)) (6-e.2.rev.length)
      (by dsimp only [beginAt];have := e.2.short;omega))
  simpa [fromEarly,beginAt,flag,advance,CRC.append] using path

def undo (s : Stamp) (b : UInt8) := s.map (CRC.Header.before [b])

theorem undo_byte (s : Stamp) (b : UInt8) : advance (undo s b) [b] = s := by
  cases s <;> simp [undo,advance,CRC.Header.recovers]

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language
open Wire

def halfBytes (m : Fin 3) (lo : UInt8) (s : Stamp) :=
  priorBytes m 0 (undo s lo) ++ [lo]

theorem half_reach (m : Fin 3) (lo : UInt8) (s : Stamp) :
    Reaches (halfBytes m lo s) (endOf ⟨0,.high m lo,s⟩) := by
  have hit := prior_reach m 0 (undo s lo) (by decide) (by simp)
  have waiting : endOf ⟨0,.low m,undo s lo⟩ = .need (.data ⟨0,.low m,undo s lo⟩) := by
    simp [endOf,Body.boundary]
  rw [waiting] at hit
  have adv := hit.byte lo
  simpa [halfBytes,tick,Body.boundary,Body.next,Phase.next,undo_byte] using adv

def lower (n : Fin 65536) := UInt8.ofNat n.val
def upper (n : Fin 65536) := UInt8.ofNat (n.val/256)

theorem split_length (n : Fin 65536) : size (lower n) (upper n) = n.val := by
  rw [size,lower,upper,UInt8.toNat_ofNat',UInt8.toNat_ofNat',show 2^8 = 256 by rfl,
    Nat.mod_eq_of_lt (by omega : n.val/256 < 256)]
  exact Nat.mod_add_div ..

def endBytes (n : Fin 65536) (m : Fin 3) (s : Stamp) :=
  halfBytes m (lower n) (undo s (upper n)) ++ [upper n]

theorem end_reach (n : Fin 65536) (m : Fin 3) (s : Stamp) :
    Reaches (endBytes n m s) (endOf ⟨n,.strings m,s⟩) := by
  have hit := half_reach m (lower n) (undo s (upper n))
  have waiting : endOf ⟨0,.high m (lower n),undo s (upper n)⟩ =
      .need (.data ⟨0,.high m (lower n),undo s (upper n)⟩) := by
    simp [endOf,Body.boundary]
  rw [waiting] at hit
  have adv := hit.byte (upper n)
  simpa [endBytes,tick,Body.boundary,Body.next,Phase.next,undo_byte,split_length] using adv

def chooseTag (b : UInt8) := (BitVec.ofNat 32 (256*b.toNat)) ^^^ CRC.init

theorem checksum (b : UInt8) : CRC.Header.field (chooseTag b) = [0,b] := by
  have charge : CRC.Header.tag (chooseTag b) = size 0 b := by
    have bound := b.toNat_lt
    rw [CRC.Header.tag,chooseTag,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),size]
    simp
  rw [CRC.Header.field,charge]
  exact (sizing _ _).2.symm

def finalBytes (b : UInt8) := endBytes 0 0 (some (chooseTag b)) ++ [0]

theorem last_reach (b : UInt8) : Reaches (finalBytes b) (.need (.last b)) := by
  have start := end_reach 0 0 (some (chooseTag b))
  change Reaches _ (.need (.data ⟨0,.strings 0,some (chooseTag b)⟩)) at start
  have h := start.byte 0
  simpa [finalBytes,tick,Body.boundary,tag,checksum,expect] using h

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language
open Wire

def preimage : Index → Bytes
  | .inl (.inl (.inl n)) => endBytes ⟨n.val+1,by omega⟩ 0 none
  | .inl (.inl (.inr (n,w))) => endBytes n 0 (some (sampleState n w))
  | .inl (.inr (n,m,c)) => endBytes n ⟨m.val+1,by omega⟩ c
  | .inr (.inl (.inl (n,m))) => priorBytes m n none
  | .inr (.inl (.inr (.inl (n,m,c)))) => priorBytes m n (some c)
  | .inr (.inl (.inr (.inr e))) => opening (earlyFlag e.1) ++ e.2.rev
  | .inr (.inr (l,m,c)) => halfBytes m l c

theorem reach_index (x : Index) : Reaches (preimage x) (endOf (fromIndex x)) := by
  rcases x with ((n|⟨n,w⟩)|⟨n,m,c⟩)|((⟨n,m⟩|⟨n,m,c⟩|e)|⟨l,m,c⟩)
  · exact end_reach ⟨n.val+1,by omega⟩ 0 none
  · exact end_reach n 0 _
  · exact end_reach n ⟨m.val+1,by omega⟩ c
  · exact prior_reach m n none (by omega) (by simp)
  · exact prior_reach m n (some c) (by omega) (by intro;omega)
  · exact early_reach e
  · exact half_reach m l c

def prefixFor : Code → Bytes
  | .inl (.inl i) => ([31,139,8] : Bytes).take i.val
  | .inl (.inr b) => finalBytes b
  | .inr x => preimage x

theorem reach (x : Code) : Reaches (prefixFor x) (.need (unpackCode x)) := by
  rcases x with (i|b)|x
  · have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> rfl
  · exact last_reach b
  · rw [← as_wait];exact reach_index _

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language

def finishWith : Code → Bytes
  | .inl (.inl i) => magicWord i
  | .inl (.inr b) => [b]
  | .inr t => (fromIndex t).probe

theorem completed (x : Code) : Ends (.need (unpackCode x)) (finishWith x) := by
  rcases x with (i|b)|t
  · exact (matches_magic i i).mpr rfl
  · exact (only_last b _).mpr rfl
  · exact (waiting (index_range t).2 _).mpr (done _)

theorem pending {pre : Bytes} {w : Wait} (hit : Reaches pre (.need w)) :
    readHeader pre = none := by
  have h := equivalent pre
  rw [Wire.Scanner.read,Wire.Scanner.fromState,hit] at h
  cases eq : readHeader pre with
  | none => rfl
  | some pair => rw [eq] at h;contradiction

theorem actual (c : Code) : Live (prefixFor c) :=
  ⟨pending (reach c),finishWith c,((reach c).right _).mpr (completed c)⟩

theorem injective {a b : Code} (same : Equivalent (prefixFor a) (prefixFor b)) :
    a = b := by
  apply separates
  intro xs
  rw [← (reach a).right,← (reach b).right]
  exact same xs

theorem minimum_codes {k : Nat} (encode : Bytes → Nat)
    (cap : ∀ bs, Live bs → encode bs < k)
    (identifies : ∀ a b, Live a → Live b → encode a = encode b → Equivalent a b) :
    566291572919328 ≤ k := by
  rw [← population]
  exact codebook.minimum (fun x => encode (prefixFor x))
    (fun x y eq => injective (identifies _ _ (actual x) (actual y) eq)) k
    (fun x => cap _ (actual x))

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language

theorem prior_length (m : Fin 3) (n : Nat) (crc : Stamp) : (priorBytes m n crc).length ≤ 10 := by
  cases crc <;> simp [priorBytes,opening,CRC.Header.bridge,CRC.Header.length] <;> omega

theorem half_length (m : Fin 3) (l : UInt8) (crc : Stamp) :
    (halfBytes m l crc).length ≤ 11 := by
  rw [halfBytes,List.length_append,List.length_singleton]
  exact Nat.succ_le_succ (prior_length ..)

theorem end_length (n : Fin 65536) (m : Fin 3) (crc : Stamp) :
    (endBytes n m crc).length ≤ 12 := by
  rw [endBytes,List.length_append,List.length_singleton]
  exact Nat.succ_le_succ (half_length ..)

theorem witness_length (x : Code) : (prefixFor x).length ≤ 13 := by
  rcases x with (i|b)|a
  · simp [prefixFor];omega
  · rw [prefixFor,finalBytes,List.length_append,List.length_singleton]
    exact Nat.succ_le_succ (end_length ..)
  · rw [prefixFor]
    rcases a with ((n|⟨n,w⟩)|⟨n,m,c⟩)|((⟨n,m⟩|⟨n,m,c⟩|e)|⟨l,m,c⟩)
    · exact Nat.le_succ_of_le (end_length ..)
    · exact Nat.le_succ_of_le (end_length ..)
    · exact Nat.le_succ_of_le (end_length ..)
    · rw [preimage];exact Nat.le_trans (prior_length ..) (by decide : 10 ≤ 13)
    · rw [preimage];exact Nat.le_trans (prior_length ..) (by decide : 10 ≤ 13)
    · have := e.2.short;simp [preimage,opening];omega
    · rw [preimage];exact Nat.le_trans (half_length ..) (by decide : 11 ≤ 13)

end RCompress.Gzip.Resume.Language
