import RCompress.Formats.Gzip.CTagsModel

namespace RCompress.Gzip.Resume.Language

def Body.boundary (q : Body) := q.skip = 0 ∧ q.stage = .strings 0
instance (q : Body) : Decidable q.boundary := by unfold Body.boundary;infer_instance

def Phase.next : Phase → UInt8 → Nat × Phase
  | .strings m,b => (0,.strings (if b = 0 then m-1 else m))
  | .low m,b => (0,.high m b)
  | .high m l,b => (size l b,.strings m)

def Body.next (q : Body) (b : UInt8) : Body :=
  let crc := advance q.crc [b]
  if q.skip = 0 then
    let z := q.stage.next b
    ⟨z.1,z.2,crc⟩
  else ⟨q.skip-1,q.stage,crc⟩

theorem peel (p : Bytes → Prop) (n : Nat) (b : UInt8) (xs : Bytes) :
    cut (n+1) p (b::xs) ↔ cut n p xs := by
  constructor
  · rintro ⟨_|⟨c,pre⟩,tail,len,holds,eq⟩
    · contradiction
    · cases eq;exact ⟨_,_,Nat.succ.inj len,holds,rfl⟩
  · rintro ⟨pre,tail,len,holds,rfl⟩
    exact ⟨b::pre,tail,by simp [len],holds,rfl⟩

theorem expose {s : Phase} (active : s ≠ .strings 0) (b : UInt8) (xs : Bytes) :
    s.Lang (b::xs) ↔ cut (s.next b).1 (s.next b).2.Lang xs := by
  cases s with
  | strings m =>
    cases m with
    | zero => contradiction
    | succ m =>
      simp only [Phase.Lang,Phase.next,atStart,Nat.succ_sub_one,next_word]
  | low m =>
    simp only [Phase.next,atStart,Phase.Lang,List.cons.injEq]
    simp
  | high m l =>
    simp [Phase.next,Phase.Lang,withLow]

theorem blank (q : Body) : q.Raw [] ↔ q.boundary := by
  rcases q with ⟨n,(_|_|_),c⟩ <;> simp [Body.Raw,cut,Phase.Lang,withLow,Body.boundary]
  rename_i m
  cases m <;> simp [Words]
  exact eq_comm

theorem boundary_raw {q : Body} (done : q.boundary) (xs : Bytes) :
    q.Raw xs ↔ xs = [] := by
  simp only [Body.Raw,done.1,done.2,atStart,Phase.Lang,Words]

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language

variable {q : Body}

theorem derivative (live : ¬ q.boundary) (b : UInt8) (xs : Bytes) :
    q.Raw (b::xs) ↔ (q.next b).Raw xs := by
  by_cases now : q.skip = 0
  · have active : q.stage ≠ .strings 0 := fun h => live ⟨now,h⟩
    simp only [Body.Raw,Body.next,now,↓reduceIte,atStart]
    exact expose active b xs
  · simp only [Body.Raw,Body.next,ite_eq_right now]
    have cutLen : q.skip = q.skip-1+1 := by omega
    conv => lhs;rw [cutLen,peel]

theorem next_crc (q : Body) (b : UInt8) : (q.next b).crc = advance q.crc [b] := by
  unfold Body.next;dsimp only;split <;> rfl

theorem ongoing (live : ¬ q.boundary) : ¬q.Accept [] := by
  rintro ⟨data,h,e⟩
  have nil := (List.append_eq_nil_iff.mp e.symm).1
  subst data
  exact live ((blank q).mp h)

theorem boundary_only (stop : q.boundary) (xs : Bytes) :
    q.Accept xs ↔ xs = tag q.crc := by
  simp only [Body.Accept,boundary_raw stop,exists_eq_left,untouched,List.nil_append]

theorem next_iff (live : ¬q.boundary) (b : UInt8) (xs : Bytes) :
    q.Accept (b::xs) ↔ (q.next b).Accept xs := by
  constructor
  · rintro ⟨_|⟨u,data⟩,raw,eq⟩
    · exact False.elim (live ((blank q).mp raw))
    · rw [List.cons_append,List.cons.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      refine ⟨_,(derivative live _ _).mp raw,?_⟩
      rw [next_crc,← moved,List.singleton_append]
  · rintro ⟨data,raw,rfl⟩
    refine ⟨b::data,(derivative live _ _).mpr raw,?_⟩
    rw [next_crc,← moved,List.singleton_append,List.cons_append]

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language
open Wire

inductive Wait where
  | first
  | second
  | method
  | flags
  | data (q : Body)
  | last (b : UInt8)
  deriving DecidableEq, Repr, BEq

abbrev State := Gate Wait Unit

def endOf (q : Body) : State :=
  if q.boundary ∧ q.crc = none then .accept () else .need (.data q)

def expect (wanted octet : UInt8) (yes : State) : State :=
  if octet = wanted then yes else .reject

def tick : Wait → UInt8 → State
  | .first,b => expect 31 b (.need .second)
  | .second,b => expect 139 b (.need .method)
  | .method,b => expect 8 b (.need .flags)
  | .flags,b => if b.toNat < 32 then endOf (beginAt b) else .reject
  | .last c,b => expect c b (.accept ())
  | .data q,b =>
    if q.boundary then
      match tag q.crc with
      | [lo,hi] => expect lo b (.need (.last hi))
      | _ => .reject
    else endOf (q.next b)

def reader : Scanner Wait Unit := ⟨.need .first,tick⟩

theorem consume (s : Wait) (b : UInt8) (xs : Bytes) :
    reader.fromState (.need s) (b::xs) = reader.fromState (tick s b) xs := rfl

@[simp] theorem incomplete (s : Wait) : reader.fromState (.need s) [] = none := rfl

theorem guarded (w b : UInt8) (next : State) (xs rest : Bytes) :
    reader.fromState (expect w b next) xs = some ((),rest) ↔
      b = w ∧ reader.fromState next xs = some ((),rest) := by
  by_cases eq : b = w <;> simp [eq,expect,Scanner.reject_eq]

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language
open Wire

theorem parts (s : CRC.Word) : ∃ a b, CRC.Header.field s = [a,b] := by
  obtain ⟨a,b,eq,_⟩ := Subfields.components (CRC.Header.tag_lt s)
  exact ⟨a,b,eq⟩

theorem high (h : UInt8) (xs rest : Bytes) :
    reader.fromState (.need (.last h)) xs = some ((),rest) ↔ xs = h::rest := by
  cases xs with
  | nil => simp
  | cons y xs => rw [consume,tick,guarded,Scanner.accept_eq];simp

theorem finished {q : Body} (h : q.boundary) (xs rest : Bytes) :
    reader.fromState (endOf q) xs = some ((),rest) ↔ xs = tag q.crc ++ rest := by
  rw [endOf]
  cases eq : q.crc with
  | none => simp [h,tag,Scanner.accept_eq]
  | some x =>
    obtain ⟨a,b,parts⟩ := parts x
    rw [ite_eq_right (by simp),tag,parts]
    cases xs with
    | nil => simp
    | cons z zs =>
      rw [consume,tick,ite_eq_left h,eq,tag,parts]
      simp only [guarded,high,List.cons_append,List.nil_append,List.cons.injEq]

theorem body (q : Body) (xs rest : Bytes) :
    reader.fromState (endOf q) xs = some ((),rest) ↔
      ∃ data, q.Accept data ∧ xs = data ++ rest := by
  induction xs generalizing q with
  | nil =>
    by_cases done : q.boundary
    · rw [finished done];simp only [boundary_only done,exists_eq_left]
    · simp [endOf,done]
      intro x ok eq;subst x;exact False.elim (ongoing done ok)
  | cons x xs ih =>
    by_cases done : q.boundary
    · rw [finished done];simp only [boundary_only done,exists_eq_left]
    rw [endOf,ite_eq_right (by simp [done]),consume,tick,ite_eq_right done,ih]
    constructor
    · rintro ⟨data,ok,rfl⟩
      exact ⟨x::data,(next_iff done ..).mpr ok,rfl⟩
    · rintro ⟨_|⟨b,data⟩,ok,eq⟩
      · exact False.elim (ongoing done ok)
      · rw [List.cons_append,List.cons.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        exact ⟨_,(next_iff done ..).mp ok,rfl⟩

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language
open Wire

theorem skip_known (a b : Wait) (byte : UInt8) (eq : ∀ x, tick a x = expect byte x (.need b))
    (xs rest : Bytes) : reader.fromState (.need a) xs = some ((),rest) ↔
      ∃ ys, xs = byte :: ys ∧ reader.fromState (.need b) ys = some ((),rest) := by
  cases xs with
  | nil => simp
  | cons x xs => rw [consume,eq,guarded];simp;grind

theorem flags_read (xs rest : Bytes) :
    reader.fromState (.need .flags) xs = some ((),rest) ↔
    ∃ (f : UInt8) (data : Bytes), f.toNat < 32 ∧ xs = f::(data++rest) ∧ (beginAt f).Accept data := by
  cases xs with
  | nil => simp
  | cons f ys =>
    rw [consume,tick]
    split
    next ok => rw [body];simp only [List.cons.injEq];grind
    next bad => simp [Scanner.reject_eq];grind

theorem expect_body (xs rest : Bytes) :
    reader.read xs = some ((),rest) ↔
      ∃ (f : UInt8) (data : Bytes), f.toNat < 32 ∧
        xs = opening f ++ (data++rest) ∧ (beginAt f).Accept data := by
  change reader.fromState (.need .first) xs = _ ↔ _
  rw [skip_known .first .second 31 (fun _ => rfl)]
  simp only [skip_known .second .method 139 (fun _ => rfl),
    skip_known .method .flags 8 (fun _ => rfl),flags_read]
  constructor
  · rintro ⟨_,rfl,_,rfl,_,rfl,f,data,ok,rfl,h⟩
    exact ⟨_,_,ok,rfl,h⟩
  · rintro ⟨f,data,ok,rfl,h⟩
    exact ⟨_,rfl,_,rfl,_,rfl,_,_,ok,rfl,h⟩

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language
open Wire

theorem exact (xs rest : Bytes) :
    reader.read xs = some ((),rest) ↔ ∃ h : Header, h.Valid ∧ xs = h.bytes ++ rest := by
  rw [expect_body]
  constructor
  · rintro ⟨f,data,ok,rfl,read⟩
    obtain ⟨h,valid,_,eq⟩ := (beginning ok).mp read
    exact ⟨h,valid,by rw [eq,List.append_assoc]⟩
  · rintro ⟨h,valid,rfl⟩
    obtain ⟨f,data,ok,eq,read⟩ := (whole h.bytes).mp (present.mpr ⟨h,valid,rfl⟩)
    exact ⟨_,_,ok,by rw [eq,List.append_assoc],read⟩

theorem equivalent (xs : Bytes) :
    reader.read xs = (readHeader xs).map (fun v => ((),v.2)) := by
  apply Option.ext
  rintro ⟨⟨⟩,rest⟩
  simp only [exact,Option.map_eq_some_iff,Prod.exists,read_iff,Prod.mk.injEq,true_and]
  grind

def Ends (s : State) (xs : Bytes) := reader.fromState s xs = some ((),[])

theorem initial (xs : Bytes) : Ends reader.start xs ↔ Whole xs := by
  change reader.read xs = _ ↔ _
  simp only [exact,present,List.append_nil]

theorem body_ends (q : Body) (xs : Bytes) : Ends (endOf q) xs ↔ q.Accept xs := by
  rw [Ends,body];simp

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language

def check (xs : Bytes) (i : Nat) :=
  let (s,rest) := reader.feed reader.start (xs.take i)
  reader.feed s (rest ++ xs.drop i)

theorem cuts (xs : Bytes) (i : Nat) : check xs i = reader.feed reader.start xs := by
  have h := reader.resume reader.start (xs.take i) (xs.drop i)
  rw [List.take_append_drop] at h;exact h.symm

end RCompress.Gzip.Resume.Language
