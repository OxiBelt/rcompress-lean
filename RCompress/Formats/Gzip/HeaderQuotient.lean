import RCompress.Formats.Gzip.CClueModel

namespace RCompress.Gzip.Resume.Language

theorem larger (s : Phase) (yes : s ≠ .strings 0) :
    ∃ more, s.Lang more ∧ (more.length = s.minimum+2 ∨ more.length = s.minimum+256) := by
  cases s with
  | strings m =>
    cases m with
    | zero => contradiction
    | succ m =>
      refine ⟨[7,7] ++ (0::List.replicate m 0),?_,.inl ?_⟩
      · exact ⟨[7,7],_,by decide,words_nil m,rfl⟩
      · simp [Phase.minimum]
  | low m =>
    let data : Bytes := List.replicate (256+m) 0
    refine ⟨0::1::data,?_,.inr ?_⟩
    · exact ⟨0,1::data,⟨1,data,padding 256 m,rfl⟩,rfl⟩
    · simp [data,Phase.minimum];omega
  | high m l =>
    let data : Bytes := List.replicate (size l 1 + m) 0
    refine ⟨1::data,?_,.inr ?_⟩
    · exact ⟨1,data,padding _ _,rfl⟩
    · simp [data,Phase.minimum,size];omega

theorem varied (q : Body) (yes : q.stage ≠ .strings 0) :
    ∃ more, q.Raw more ∧ (more.length = q.short.length+2 ∨ more.length = q.short.length+256) := by
  obtain ⟨more,ok,eq⟩ := larger q.stage yes
  exact ⟨List.replicate q.skip 0 ++ more,⟨_,_,List.length_replicate,ok,rfl⟩,
    by simp [Body.short];omega⟩

theorem fixed {q : Body} (eq : q.stage = .strings 0) {xs : Bytes} (ok : q.Raw xs) :
    xs.length = q.skip := by
  obtain ⟨a,b,len,h,rfl⟩ := ok
  rw [eq,Phase.Lang,Words] at h
  rw [h,List.append_nil,len]

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language

def code (n : Nat) (s : CRC.Word) : BitVec 16 :=
  BitVec.ofNat 16 (CRC.jump n s).toNat

def represent (n : Nat) (s : BitVec 16) :=
  CRC.unticks (8*n) (BitVec.ofNat 32 s.toNat)

theorem onto (n : Nat) (s : BitVec 16) : code n (represent n s) = s := by
  rw [code,represent,CRC.jump_eq,CRC.forwardsMany,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le s.isLt (by decide : 2^16 ≤ 2^32))]
  simp

theorem projected {x y : CRC.Word} (xs : Bytes) :
    code xs.length x = code xs.length y ↔
      CRC.Header.field (CRC.run x xs) = CRC.Header.field (CRC.run y xs) := by
  rw [code,code,CRC.jump_eq,CRC.jump_eq]
  have eq := CRC.Header.key_iff (x := x) (y := y) (xs := xs) (ys := xs)
    (k := 0) rfl (by decide)
  rw [and_self] at eq
  exact eq

theorem matches_field {q r : Body} {xs : Bytes} (same : Same q r)
    (enabled : q.crc.isSome = r.crc.isSome) (cover : q.Raw xs) :
    tag (advance q.crc xs) = tag (advance r.crc xs) := by
  obtain ⟨ys,_,eq⟩ := (same _).mp (show q.Accept (xs++tag (advance q.crc xs))
    from ⟨_,cover,rfl⟩)
  have len := congrArg List.length eq
  rw [List.length_append,List.length_append,field_size,field_size,advances,advances,
    enabled] at len
  have equal : xs.length = ys.length := by omega
  have left := congrArg (List.take xs.length) eq
  rw [List.take_left,List.take_left' equal.symm] at left
  rw [← left] at eq
  exact List.append_cancel_left eq

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language

def Related (q r : Body) :=
  q.skip = r.skip ∧ q.stage = r.stage ∧
    if q.stage = .strings 0 then q.crc.map (code q.skip) = r.crc.map (code q.skip)
    else q.crc = r.crc

theorem fixed_agree {n : Nat} {x y : CRC.Word} :
    Same ⟨n,.strings 0,some x⟩ ⟨n,.strings 0,some y⟩ ↔ code n x = code n y := by
  constructor
  · intro h
    let a : Body := ⟨n,.strings 0,some x⟩
    have fee := matches_field h rfl (fits a)
    have e := (projected (x := x) (y := y) a.short).mpr fee
    have len : a.short.length = n := fixed rfl (fits a)
    rwa [len] at e
  · intro eq xs
    have combine {ys : Bytes} (h : (Body.mk n (.strings 0) (some x)).Raw ys) :
        tag (advance (some x) ys) = tag (advance (some y) ys) :=
      (projected ys).mp (by rw [fixed rfl h];exact eq)
    constructor
    · rintro ⟨data,raw,rfl⟩;exact ⟨_,raw,congrArg (data++·) (combine raw)⟩
    · rintro ⟨data,raw,rfl⟩;exact ⟨_,raw,congrArg (data++·) (combine raw).symm⟩

theorem all_bits {n : Nat} {s : Phase} {x y : CRC.Word} (many : s ≠ .strings 0)
    (h : Same ⟨n,s,some x⟩ ⟨n,s,some y⟩) : x = y := by
  let q := Body.mk n s (some x)
  have agrees (xs : Bytes) (yes : q.Raw xs) :
      CRC.Header.field (CRC.run x xs) = CRC.Header.field (CRC.run y xs) :=
    matches_field h rfl yes
  obtain ⟨more,cover,eq⟩ := varied q many
  rcases eq with near|far
  · exact CRC.Header.distinguish near (agrees _ (fits q)) (agrees _ cover)
  · exact CRC.Header.far far (agrees _ (fits q)) (agrees _ cover)

theorem exact_iff {q r : Body} (left : q.stage.m ≤ 2) (right : r.stage.m ≤ 2) :
    Same q r ↔ Related q r := by
  constructor
  · intro same
    obtain ⟨n,f,u⟩ := q
    obtain ⟨m,g,v⟩ := r
    obtain ⟨rfl,rfl,status⟩ : n = m ∧ f = g ∧ u.isSome = v.isSome :=
      skeleton same left right
    refine ⟨rfl,rfl,?_⟩
    cases u <;> cases v <;> first | contradiction | skip
    · simp
    dsimp only
    split
    next e => subst f;exact congrArg some (fixed_agree.mp same)
    next ne => exact congrArg some (all_bits ne same)
  · obtain ⟨n,f,u⟩ := q
    obtain ⟨m,g,v⟩ := r
    rintro ⟨h,k,t⟩
    change n = m at h
    change f = g at k
    subst m;subst g
    dsimp only at t
    split at t
    next eq =>
      subst f
      cases u <;> cases v <;> simp at t
      · exact fun _ => Iff.rfl
      · exact fixed_agree.mpr t
    next => subst v;exact fun _ => Iff.rfl

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language
open CRC

/-- Compute the image of the top bit under n inverse byte shifts
    by squaring. Only the low bit of n needs individual inverse steps. -/
def power (n : Nat) : Word :=
  if n = 0 then top else
    let a := power (n/2)
    unticks (8*(n%2)) (product a a)
termination_by n
decreasing_by omega

theorem backward (n : Nat) : ticks (8*n) (power n) = top := by
  rw [power]
  split
  next h => subst n;rfl
  next ne =>
    dsimp only
    rw [show 8*n = 8*(n/2)+8*(n/2)+8*(n%2) by omega,ticks_add,forwardsMany,
      ticks_add,← action,backward (n/2),identity,backward (n/2)]
termination_by n
decreasing_by omega

def sampleState (n : Nat) (v : BitVec 16) : Word :=
  product (power n) (BitVec.ofNat 32 v.toNat)

theorem sample_eq (n : Nat) (v : BitVec 16) : sampleState n v = represent n v := by
  have h : ticks (8*n) (sampleState n v) = BitVec.ofNat 32 v.toNat := by
    rw [sampleState,← action,backward,identity]
  rw [represent,← h,rewind]

theorem same_code (n : Nat) (v : BitVec 16) : code n (sampleState n v) = v := by
  rw [sample_eq,onto]

theorem substitute (n : Nat) (x : Word) :
    Same ⟨n,.strings 0,some x⟩ ⟨n,.strings 0,some (sampleState n (code n x))⟩ :=
  fixed_agree.mpr (same_code ..).symm

theorem budget {n : Nat} (small : n < 65536) : levels n ≤ 16 :=
  (levels_iff ..).mpr small

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language
open CRC

theorem code_add (n : Nat) (x y : Word) :
    code n (x ^^^ y) = code n x ^^^ code n y := by
  rw [code,code,code,jump_eq,jump_eq,jump_eq,ticks_xor]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

theorem collapse (n k : Nat) (x : Word) :
    code n (ticks (8*k) x) = code (n+k) x := by
  rw [code,code,jump_eq,jump_eq,Nat.mul_add,ticks_add]

def consumeBytes (n : Nat) (v : BitVec 16) (data : Bytes) :=
  v ^^^ code (n-data.length) (run 0#32 data)

theorem consume_eq {data : Bytes} {n : Nat} (room : data.length ≤ n) (x : Word) :
    consumeBytes n (code n x) data = code (n-data.length) (run x data) := by
  have h := CRC.combine x [] data
  change run x data = ticks (8*data.length) x ^^^ run 0#32 data at h
  conv => rhs; rw [h,code_add,collapse,Nat.sub_add_cancel room]
  rfl

def consumeByte (n : Nat) (v : BitVec 16) (b : UInt8) := v ^^^ code n (byte b)

theorem byte_eq (n : Nat) (x : Word) (b : UInt8) :
    consumeByte (n+1) (code (n+1) x) b = code n (step x b) := by
  rw [step,show 8 = 8*1 by rfl,collapse,code_add];rfl

end RCompress.Gzip.Resume.Language
