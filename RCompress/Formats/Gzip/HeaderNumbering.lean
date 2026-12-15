import RCompress.Formats.Gzip.CBankModel

namespace RCompress.CRC.Header

theorem byte_recovered (x : UInt8) :
    UInt8.ofNat (byte x).toNat = x := by
  have h := x.toNat_lt
  rw [byte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),UInt8.ofNat_toNat]

theorem head (x : UInt8) (xs : Bytes) :
    UInt8.ofNat (assemble (x::xs)).toNat = x := by
  have h := first (assemble (x::xs))
  have eq : lowWord 8 (assemble (x::xs)) = byte x := by
    have a := lowAssembled (x::xs) 1
    simpa [assemble] using a
  have k := congrArg (fun z => UInt8.ofNat z.toNat) (h.trans eq)
  simpa [byte_recovered] using k

theorem tail (x : UInt8) {xs : Bytes} (sz : xs.length ≤ 3) :
    assemble (x::xs) >>> 8 = assemble xs := by
  have ok : ∀ i < 8, (assemble xs <<< 8).getLsbD i = false := by intro i h;simp [h]
  rw [assemble,shift_xor,byte_shift,BitVec.zero_xor,← ticks_low_zero _ _ ok,spilled xs sz]

theorem decoded {xs : Bytes} (sz : xs.length ≤ 4) : digits xs.length (assemble xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at sz
    rw [List.length_cons,digits,head,tail x (by omega),ih (by omega)]

def readFree (initial : Word) (n : Nat) (s : Word) :=
  digits n (initial ^^^ unticks (8*n) s)

theorem free {xs : Bytes} (sz : xs.length ≤ 4) (initial : Word) :
    readFree initial xs.length (run initial xs) = xs := by
  rw [readFree,packedEq _ _ sz,rewind,← BitVec.xor_assoc,BitVec.xor_self,
    BitVec.zero_xor,decoded sz]

end RCompress.CRC.Header

namespace RCompress.Gzip.Resume.Language
open Wire

def fin (k n : Nat) (pos : 0 < k) : Fin k := ⟨n%k,Nat.mod_lt _ pos⟩

def chooseFlag : Bytes → Early
  | [] => ⟨0,⟨[],by decide⟩⟩
  | f::xs =>
    if h : xs.length < 4 then ⟨flagIndex f,⟨xs,h⟩⟩ else ⟨0,⟨[],by decide⟩⟩

def findEarly (n : Nat) (x : CRC.Word) :=
  chooseFlag (CRC.Header.readFree (CRC.run CRC.init [31,139,8]) (7-n) x)

def tailCode (n m : Nat) (s : Stamp) : AfterLength :=
  if m = 0 then match s with
    | none => .inl (.inl (fin 65535 (n-1) (by decide)))
    | some x => .inl (.inr (fin 65536 n (by decide),code n x))
  else .inr (fin 65536 n (by decide),fin 2 (m-1) (by decide),s)

def frontCode (n m : Nat) : Stamp → BeforeLength
  | none => .inl (fin 7 n (by decide),fin 3 m (by decide))
  | some x =>
    if n < 3 then .inr (.inl (fin 3 n (by decide),fin 3 m (by decide),x))
    else .inr (.inr (findEarly n x))

def bodyCode (q : Body) : Index :=
  match q.stage with
  | .strings m => .inl (tailCode q.skip m q.crc)
  | .low m => .inr (.inl (frontCode q.skip m q.crc))
  | .high m lo => .inr (.inr (lo,fin 3 m (by decide),q.crc))

def packCode : Wait → Code
  | .first => .inl (.inl 0)
  | .second => .inl (.inl 1)
  | .method => .inl (.inl 2)
  | .flags => .inl (.inl 3)
  | .last b => .inl (.inr b)
  | .data q => .inr (bodyCode q)

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language

theorem unpackEarly (e : Early) :
    findEarly (6-e.2.rev.length) (CRC.run CRC.init (opening (earlyFlag e.1) ++ e.2.rev)) = e := by
  have prefixEq : opening (earlyFlag e.1) ++ e.2.rev = [31,139,8] ++ earlyWord e := rfl
  have sz : (earlyWord e).length = e.2.rev.length+1 := rfl
  have h := e.2.short
  rw [findEarly,prefixEq,CRC.append,show 7-(6-e.2.rev.length) = (earlyWord e).length by omega,
    CRC.Header.free (by omega),earlyWord,chooseFlag,dite_eq_left h,(flag_bits _).2.2.2]

theorem early_exact (e : Early) :
    bodyCode (fromEarly e) = .inr (.inl (.inr (.inr e))) := by
  have actual := early_phase e
  have short := e.2.short
  rw [bodyCode,actual]
  simp only [fromEarly,frontCode,ite_eq_right (by omega : ¬6-e.2.rev.length < 3),
    unpackEarly]

theorem fin_value (n : Nat) (x : Fin n) (h : 0 < n) : fin n x.val h = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

theorem roundtripIndex (x : Index) : bodyCode (fromIndex x) = x := by
  rcases x with ((n|⟨n,w⟩)|⟨n,m,c⟩)|((⟨n,m⟩|⟨n,m,c⟩|e)|⟨l,m,c⟩)
  all_goals first | exact early_exact _ | skip
  all_goals simp [fromIndex,fromAfter,fromBefore,bodyCode,tailCode,frontCode,fin_value,
    same_code]

theorem roundtripCode (x : Code) : packCode (unpackCode x) = x := by
  rcases x with (i|b)|x
  · have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> rfl
  · rfl
  · rw [unpackCode,packCode,roundtripIndex]

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language

theorem fin_small {k n : Nat} (p : 0 < k) (small : n < k) :
    (fin k n p).val = n := Nat.mod_eq_of_lt small

theorem inverse (q : Body) (frame : q.Frame) (waiting : q.Waiting) :
    Same q (fromIndex (bodyCode q)) := by
  obtain ⟨n,s,c⟩ := q
  obtain ⟨small,allowed,condition⟩ := frame
  change n < 65536 at small
  cases s with
  | strings m =>
    change m ≤ 2 at allowed
    by_cases zero : m = 0
    · subst m
      cases c with
      | none =>
        have pos : 0 < n := by simp [Body.Waiting,Body.boundary] at waiting;omega
        have le : n-1 < 65535 := by omega
        simp only [bodyCode,tailCode,↓reduceIte,fromIndex,fromAfter,fin_small _ le,
          Nat.sub_add_cancel pos]
        exact fun _ => Iff.rfl
      | some w =>
        simp only [bodyCode,tailCode,↓reduceIte,fromIndex,fromAfter,fin_small _ small]
        exact substitute n w
    · have le : m-1 < 2 := by omega
      simp only [bodyCode,tailCode,ite_eq_right zero,fromIndex,fromAfter,
        fin_small _ le,fin_small _ small,Nat.sub_add_cancel (show 1 ≤ m by omega)]
      exact fun _ => Iff.rfl
  | high m lo =>
    have eq : n = 0 := condition
    subst n
    have bound : m < 3 := Nat.lt_succ_of_le allowed
    simp only [bodyCode,fromIndex,fin_small _ bound]
    exact fun _ => Iff.rfl
  | low m =>
    have bound : m < 3 := Nat.lt_succ_of_le allowed
    obtain ⟨le,early⟩ := condition
    have cap : n < 7 := Nat.lt_succ_of_le le
    cases c with
    | none =>
      simp only [bodyCode,frontCode,fromIndex,fromBefore,fin_small _ cap,fin_small _ bound]
      exact fun _ => Iff.rfl
    | some w =>
      by_cases late : n < 3
      · simp only [bodyCode,frontCode,ite_eq_left late,fromIndex,fromBefore,fin_small _ late,
          fin_small _ bound]
        exact fun _ => Iff.rfl
      · obtain ⟨e,eq⟩ := early rfl (Nat.le_of_not_gt late)
        rw [eq,early_exact]
        exact fun _ => Iff.rfl

theorem encode_equal {a b : Body} (similar : Related a b) : bodyCode a = bodyCode b := by
  obtain ⟨m,s,c⟩ := a
  obtain ⟨n,t,d⟩ := b
  obtain ⟨count,shape,same⟩ := similar
  change m = n at count
  change s = t at shape
  subst t;subst n
  dsimp only at same
  split at same
  next closed =>
    subst s
    cases c <;> cases d <;> simp_all [bodyCode,tailCode]
  next => subst d;rfl

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language
open Wire

def Equal (a b : Wait) := ∀ xs, Ends (.need a) xs ↔ Ends (.need b) xs

theorem Equal.symm {a b : Wait} (eq : Equal a b) : Equal b a := fun xs => (eq xs).symm

theorem waiting {q : Body} (ok : q.Waiting) (xs : Bytes) :
    Ends (.need (.data q)) xs ↔ q.Accept xs := by
  rw [← body_ends,endOf,ite_eq_right ok]

theorem body_index {x y : Index} (eq : Equal (.data (fromIndex x)) (.data (fromIndex y))) :
    x = y := by
  obtain ⟨a,first⟩ := index_range x
  obtain ⟨b,last⟩ := index_range y
  have same : Same (fromIndex x) (fromIndex y) :=
    fun xs => (waiting first xs).symm.trans ((eq xs).trans (waiting last xs))
  have key := encode_equal ((exact_iff a.2.1 b.2.1).mp same)
  rwa [roundtripIndex,roundtripIndex] at key

theorem magic_reject (i : Fin 4) (xs : Bytes) : ¬Ends (.need (startState i)) (255::xs) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have rejected : tick (startState i) 255 = .reject := by
    rcases h with rfl|rfl|rfl|rfl <;> rfl
  rw [Ends,consume,rejected,Scanner.reject_eq]
  simp

def magicWord (i : Fin 4) : Bytes := ([31,139,8,0,0,0,0,0,0,255] : Bytes).drop i.val

theorem matches_magic (i j : Fin 4) : Ends (.need (startState i)) (magicWord j) ↔ i = j := by
  unfold Ends
  revert i j
  decide +kernel

theorem long (i : Fin 4) : 2 < (magicWord i).length := by revert i;decide +kernel

theorem only_last (b : UInt8) (xs : Bytes) : Ends (.need (.last b)) xs ↔ xs = [b] :=
  high b xs []

theorem separate_magic {i : Fin 4} {q : Body} (wait : q.Waiting) :
    ¬ Equal (startState i) (.data q) := by
  intro eq
  by_cases stop : q.boundary
  · have valid := (eq _).mp ((matches_magic i i).mpr rfl)
    have only := (boundary_only stop _).mp ((waiting wait _).mp valid)
    have len := congrArg List.length only
    rw [field_size] at len
    have := long i
    split at len <;> omega
  · have good := (next_iff stop 255 _).mpr (done (q.next 255))
    exact magic_reject _ _ ((eq _).mpr ((waiting wait _).mpr good))

theorem separate_last {b : UInt8} {q : Body} (wait : q.Waiting) :
    ¬ Equal (.last b) (.data q) := by
  intro eq
  by_cases stop : q.boundary
  · have good := (eq _).mp ((only_last b [b]).mpr rfl)
    have len := congrArg List.length ((boundary_only stop _).mp ((waiting wait _).mp good))
    rw [List.length_singleton,field_size] at len
    split at len <;> omega
  · have all (x : UInt8) : x = b :=
      (List.cons.inj ((only_last _ _).mp ((eq _).mpr
        ((waiting wait _).mpr ((next_iff stop x _).mpr (done _)))))).1
    exact (by decide : (0:UInt8) ≠ 1) ((all 0).trans (all 1).symm)

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language

def ambiguous : Bytes := [8,0,0,0,0,0,0,0]

theorem first_attempt : Ends (.need .method) ambiguous ∧ Ends (.need .flags) ambiguous := by
  unfold Ends;decide +kernel

theorem heads {i : Fin 4} {b : UInt8} : ¬Equal (startState i) (.last b) := by
  intro eq
  have h := (only_last _ _).mp ((eq _).mp ((matches_magic i i).mpr rfl))
  have bad := long i
  rw [h,List.length_singleton] at bad
  omega

theorem separates {x y : Code} (eq : Equal (unpackCode x) (unpackCode y)) : x = y := by
  rcases x with (i|b)|a <;> rcases y with (j|d)|c
  · have same := (matches_magic i j).mp ((eq _).mpr ((matches_magic j j).mpr rfl))
    rw [same]
  · exact False.elim (heads eq)
  · exact False.elim (separate_magic (index_range _).2 eq)
  · exact False.elim (heads eq.symm)
  · have same := (only_last d _).mp ((eq _).mp ((only_last b _).mpr rfl))
    rw [(List.cons.inj same).1]
  · exact False.elim (separate_last (index_range _).2 eq)
  · exact False.elim (separate_magic (index_range _).2 eq.symm)
  · exact False.elim (separate_last (index_range _).2 eq.symm)
  · rw [body_index (x := a) (y := c) eq]

def Wait.Valid : Wait → Prop
  | .data q => q.Frame ∧ q.Waiting
  | _ => True

theorem unpack_ok (x : Code) : (unpackCode x).Valid := by
  rcases x with (i|b)|a
  · have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> exact True.intro
  · exact True.intro
  · exact index_range _

theorem restores {w : Wait} (ok : w.Valid) : Equal w (unpackCode (packCode w)) := by
  cases w with
  | data q =>
    intro xs
    rw [waiting (q := q) ok.2,packCode,unpackCode,waiting (index_range _).2]
    exact inverse _ ok.1 ok.2 _
  | _ => exact fun _ => Iff.rfl

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language
open Wire

theorem factor {state : State} {xs rest : Bytes}
    (ok : reader.fromState state xs = some ((),rest)) :
    ∃ pre, Ends state pre ∧ xs = pre ++ rest := by
  induction xs generalizing state with
  | nil =>
    cases state with
    | need => contradiction
    | reject => contradiction
    | accept =>
      simp [Scanner.accept_eq] at ok
      subst rest;exact ⟨[],rfl,rfl⟩
  | cons x xs ih =>
    cases state with
    | need w =>
      obtain ⟨pre,yes,rfl⟩ := ih (state := tick w x) ok
      exact ⟨x::pre,yes,rfl⟩
    | reject => rw [Scanner.reject_eq] at ok;contradiction
    | accept u =>
      rw [Scanner.accept_eq] at ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      exact ⟨[],rfl,rfl⟩

theorem complete_iff (state : State) (xs rest : Bytes) :
    reader.fromState state xs = some ((),rest) ↔ ∃ pre, Ends state pre ∧ xs = pre ++ rest := by
  refine ⟨factor,?_⟩
  rintro ⟨pre,yes,rfl⟩
  exact Scanner.append_ok yes rest

theorem same_result {w v : Wait} (eq : Equal w v) (tail : Bytes) :
    reader.fromState (.need w) tail = reader.fromState (.need v) tail := by
  apply Option.ext
  rintro ⟨⟨⟩,rest⟩
  unfold Equal at eq
  simp only [complete_iff,eq]

def freeze (w : Wait) := codebook.rank (packCode w)
def thaw (i : Nat) := unpackCode (codebook.unrank i)

theorem resumed {w : Wait} (ok : w.Valid) (tail : Bytes) :
    reader.fromState (.need (thaw (freeze w))) tail = reader.fromState (.need w) tail := by
  rw [thaw,freeze,codebook.decode]
  exact (same_result (restores ok) _).symm

end RCompress.Gzip.Resume.Language
