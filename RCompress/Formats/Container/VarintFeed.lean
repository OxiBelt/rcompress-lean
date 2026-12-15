import RCompress.Core.ByteScan
import RCompress.Core.Varint

namespace RCompress.Wire.Varint.Stream

/-- Bytes received before the terminating octet, in transmission order. -/
def High (a : Bytes) := ∀ b ∈ a, 128 ≤ b.toNat

def Pending (a : Bytes) := High a ∧ a.length < 9

def value : Bytes → Nat → Nat
  | [],n => n
  | b::bs,n => b.toNat-128 + 128*value bs n

theorem append (a b : Bytes) (n : Nat) : value (a++b) n = value a (value b n) := by
  induction a with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,value,value,ih]

theorem shift (a : Bytes) (n : Nat) :
    value a n = value a 0 + 128^a.length * n := by
  induction a with
  | nil => simp [value]
  | cons x xs ih =>
    rw [value,value,ih,List.length_cons,Nat.pow_succ',Nat.mul_add,Nat.mul_assoc]
    omega

theorem bound (a : Bytes) : value a 0 < 128^a.length := by
  induction a with
  | nil => decide
  | cons x xs ih =>
    rw [value,List.length_cons,Nat.pow_succ']
    have := x.toNat_lt
    omega

theorem digit {a b : UInt8} (ha : 128 ≤ a.toNat) (hb : 128 ≤ b.toNat)
    {m n : Nat} (same : a.toNat-128+128*m = b.toNat-128+128*n) :
    a = b ∧ m = n := by
  have := a.toNat_lt
  have := b.toNat_lt
  have eq : a.toNat = b.toNat := by omega
  exact ⟨by simpa using congrArg UInt8.ofNat eq,by omega⟩

end RCompress.Wire.Varint.Stream

namespace RCompress.Wire.Varint.Stream

variable {a b : Bytes} {s : UInt8} {n : Nat}

theorem more (high : High a) (yes : 128 ≤ s.toNat) : High (a++[s]) := by
  intro b h
  rcases List.mem_append.mp h with hit | hit
  · exact high _ hit
  · simpa [List.mem_singleton.mp hit] using yes

theorem splitFirst (ok : Spells n (s::b)) (yes : 128 ≤ s.toNat) :
    ∃ m, Spells m b ∧ n = s.toNat-128 + 128*m := by
  cases ok with
  | stop => omega
  | more _ _ h => exact ⟨_,h,rfl⟩

theorem separate (high : High a) :
    Spells n (a++b) ↔ ∃ m, Spells m b ∧ n = value a m := by
  induction a generalizing n with
  | nil => simp [value]
  | cons x xs ih =>
    obtain ⟨yes,rest⟩ := List.forall_mem_cons.mp high
    rw [List.cons_append]
    constructor
    · intro ok
      obtain ⟨_,h,rfl⟩ := splitFirst ok yes
      obtain ⟨m,hit,rfl⟩ := (ih rest).mp h
      exact ⟨_,hit,rfl⟩
    · rintro ⟨m,hit,rfl⟩
      exact .more _ yes ((ih rest).mpr ⟨_,hit,rfl⟩)

theorem incomplete (high : High a) : ¬Spells n a := by
  intro ok
  obtain ⟨_,impossible,_⟩ := (separate (b := []) high).mp (by simpa using ok)
  cases impossible

theorem stopped (high : High a) (low : s.toNat < 128) :
    Spells n (a++s::b) ↔ b = [] ∧ n = value a s.toNat := by
  rw [separate high]
  constructor
  · rintro ⟨_,ok,rfl⟩
    cases ok with
    | stop => exact ⟨rfl,rfl⟩
    | more => omega
  · rintro ⟨rfl,rfl⟩;exact ⟨_,.stop _ low,rfl⟩

end RCompress.Wire.Varint.Stream

namespace RCompress.Wire.Varint.Stream

abbrev Result := Nat × Bytes

def step (a : Bytes) (b : UInt8) : Gate Bytes Result :=
  if b.toNat < 128 then .accept (value a b.toNat,a++[b])
  else if a.length+1 < 9 then .need (a++[b]) else .reject

def scanner : Scanner Bytes Result := ⟨.need [],step⟩

end RCompress.Wire.Varint.Stream

namespace RCompress.Wire.Varint.Stream

variable {a raw xs tail : Bytes} {b : UInt8} {n : Nat}

/-- Residual language of a partial read. Keep the original spelling,
    since a directory can echo its exact nonminimal representation. -/
def Valid (a xs : Bytes) (n : Nat) (raw tail : Bytes) : Prop :=
  ∃ ys, raw = a++ys ∧ field.accepts n raw ∧ xs = ys++tail

theorem next_iff (ok : High a) : Valid a (b::xs) n raw tail ↔
    Valid (a++[b]) xs n raw tail := by
  constructor
  · rintro ⟨_ | ⟨s,ys⟩,rfl,h,eq⟩
    · rw [List.append_nil] at h
      exact (incomplete ok h.1).elim
    · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact ⟨ys,by simp,h,rfl⟩
  · rintro ⟨ys,rfl,h,rfl⟩
    exact ⟨b::ys,by simp,h,rfl⟩

theorem complete_iff (ok : Pending a) (low : b.toNat < 128) :
    Valid (a++[b]) xs n raw tail ↔
      n = value a b.toNat ∧ raw = a++[b] ∧ xs = tail := by
  constructor
  · rintro ⟨ys,rfl,⟨word,_⟩,rfl⟩
    rw [List.append_assoc,List.singleton_append] at word
    obtain ⟨rfl,rfl⟩ := (stopped ok.1 low).mp word
    simp
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨[],by simp,⟨(stopped ok.1 low).mpr ⟨rfl,rfl⟩, by simp;have := ok.2;omega⟩,rfl⟩

theorem overfull (ok : High a) (cap : 9 ≤ a.length) : ¬Valid a xs n raw tail := by
  rintro ⟨ys,rfl,⟨word,h⟩,_⟩
  obtain ⟨_,part,_⟩ := (separate ok).mp word
  have := part.bounds.1
  rw [List.length_append] at h
  omega

theorem suffix (ok : Pending a) :
    scanner.fromState (.need a) xs = some ((n,raw),tail) ↔ Valid a xs n raw tail := by
  induction xs generalizing a with
  | nil =>
    constructor
    · intro h;contradiction
    · rintro ⟨ys,rfl,⟨word,_⟩,eq⟩
      have : ys = [] := (List.append_eq_nil_iff.mp eq.symm).1
      rw [this,List.append_nil] at word
      exact (incomplete ok.1 word).elim
  | cons b xs ih =>
    rw [Scanner.need_eq,next_iff ok.1]
    change scanner.fromState (step a b) xs = _ ↔ _
    unfold step
    split
    next low => rw [Scanner.accept_eq,complete_iff ok low];simp [eq_comm,and_assoc]
    next high =>
      have good := more ok.1 (s := b) (by omega)
      split
      next room => exact ih ⟨good,by simpa⟩
      next full =>
        rw [Scanner.reject_eq]
        exact iff_of_false (by simp) (overfull good (by simp;omega))

theorem start_ok : Pending [] := by simp [Pending,High]

theorem read_iff :
    scanner.read xs = some ((n,raw),tail) ↔ field.accepts n raw ∧ xs = raw ++ tail := by
  rw [Scanner.read,show scanner.start = .need [] from rfl,suffix start_ok]
  simp [Valid]

end RCompress.Wire.Varint.Stream

namespace RCompress.Wire.Varint.Stream

variable {a xs t tail : Bytes}

theorem before (ok : Pending a) :
    scanner.feed (.need a) xs = (.need t,tail) ↔
      Pending (a++xs) ∧ t = a++xs ∧ tail = [] := by
  induction xs generalizing a with
  | nil => simp [Scanner.feed,ok,eq_comm]
  | cons b xs ih =>
    rw [Scanner.need_cons]
    change scanner.feed (step a b) xs = _ ↔ _
    unfold step
    split
    next low =>
      have no : ¬Pending (a++b::xs) := fun h => by
        have := h.1 b (by simp)
        omega
      simp [Scanner.accepted,no]
    next high =>
      split
      next room =>
        rw [ih ⟨more ok.1 (by omega),by simpa⟩]
        simp
      next full =>
        have no : ¬Pending (a++b::xs) := fun h => by
          have := h.2
          simp only [List.length_append,List.length_cons] at this
          omega
        simp [no,Scanner.rejected]

theorem reachable : scanner.feed scanner.start xs = (.need t,tail) ↔
    Pending xs ∧ t = xs ∧ tail = [] := by
  rw [show scanner.start = .need [] from rfl]
  simpa only [List.nil_append] using
    (before (xs := xs) (t := t) (tail := tail) start_ok)

theorem steps (ok : Pending a) (xs : Bytes) : a.length + scanner.calls (.need a) xs ≤ 9 := by
  induction xs generalizing a with
  | nil => simpa [Scanner.calls] using Nat.le_of_lt ok.2
  | cons b xs ih =>
    rw [Scanner.calls]
    change a.length + (scanner.calls (step a b) xs + 1) ≤ 9
    have h := ok.2
    unfold step
    split
    next => cases xs <;> simp [Scanner.calls] <;> omega
    next high =>
      split
      next room =>
        have recbound := ih (a := a++[b]) ⟨more ok.1 (by omega),by simpa⟩
        rw [List.length_append,List.length_singleton] at recbound
        omega
      next => cases xs <;> simp [Scanner.calls] <;> omega

theorem nine (xs : Bytes) : scanner.calls scanner.start xs ≤ min xs.length 9 :=
  Nat.le_min.mpr ⟨(by have := scanner.cost scanner.start xs;omega),
    (by simpa [scanner] using steps start_ok xs)⟩

theorem nine_high (high : High xs) (len : xs.length = 9) (tail : Bytes) :
    scanner.feed scanner.start (xs++tail) = (.reject,tail) := by
  let front := xs.take 8
  have size : front.length = 8 := by simp [front,len]
  have a : Pending front :=
    ⟨fun b h => high b (List.mem_of_mem_take h),by omega⟩
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp (show (xs.drop 8).length = 1 by simp [len])
  have hb' := high b (List.mem_of_mem_drop (by simp [hb] : b ∈ xs.drop 8))
  have eq : front++[b] = xs := by rw [← hb];exact List.take_append_drop ..
  have hit : scanner.feed scanner.start front = (.need front,[]) := reachable.mpr ⟨a,rfl,rfl⟩
  conv => lhs;arg 3;rw [← eq,List.append_assoc]
  rw [Scanner.resume,hit]
  change scanner.feed (step front b) tail = _
  rw [step,ite_eq_right (by omega),ite_eq_right (by omega),Scanner.rejected]

end RCompress.Wire.Varint.Stream

namespace RCompress.Wire.Varint.Stream.Trials

def packets (xs ys zs : Bytes) : Gate Bytes Result × Bytes :=
  let (s,r) := scanner.feed scanner.start xs
  let (u,v) := scanner.feed s (r++ys)
  scanner.feed u (v++zs)

theorem three (a b c : Bytes) : packets a b c = scanner.feed scanner.start (a++b++c) := by
  unfold packets
  rw [Scanner.resume scanner scanner.start (a++b),Scanner.resume scanner scanner.start a]

def spec (xs : Bytes) : Option (Result × Bytes) := do
  let (n,count,tail) ← field.run xs
  return ((n,xs.take count),tail)

def fieldBytes (k d terminal : Nat) : Bytes :=
  (List.range k).map (fun i => UInt8.ofNat (128+(d+i*59)%128)) ++
  [UInt8.ofNat terminal,0xff,0x80,1]

def inputs (k : Nat) : List (String × List Bytes) :=
  [("digits",(List.range 128).map fun d => fieldBytes k d ((d+17)%128)),
   ("redundant",[(List.replicate k 128)++[0,0xff,1]]),
   ("max",[(List.replicate k 255)++[127,0x80]]),
   ("truncated",[List.replicate k 128,List.replicate k 255])]

def overflow : List Bytes :=
  (List.range 128).map fun d => List.replicate 8 128 ++ [UInt8.ofNat (128+d),0,1]

end RCompress.Wire.Varint.Stream.Trials
