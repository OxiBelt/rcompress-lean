import RCompress.Formats.Gzip.ExtraIndex

namespace RCompress.Gzip.Subfields.Check

/-- Decide exactly the subfield grammar on a fixed region. Its
    enclosing XLEN is checked by the caller. -/
def accept (bs : Bytes) := (parse bs).isSome

theorem meaning {bs : Bytes} : accept bs = true ↔ ∃ xs, legal xs ∧ bs = bytes xs := by
  simp only [accept,Option.isSome_iff_exists,exact,spelling]

theorem image {xs : List Subfield} (ok : legal xs) : accept (bytes xs) = true :=
  meaning.mpr ⟨_,ok,rfl⟩

theorem empty : accept [] = true := meaning.mpr ⟨[],by simp [legal],rfl⟩

theorem positive {bs : Bytes} (ok : accept bs = true) : bs = [] ∨ 4 ≤ bs.length := by
  obtain ⟨_|⟨x,xs⟩,_,rfl⟩ := meaning.mp ok
  · exact Or.inl rfl
  · right;rw [bytes_cons,List.length_append,size];omega

def amount (l h : UInt8) := l.toNat + 256*h.toNat

theorem consume (x y l h : UInt8) (rest : Bytes) :
    accept (x::y::l::h::rest) = true ↔
    y ≠ 0 ∧ amount l h ≤ rest.length ∧ accept (rest.drop (amount l h)) = true := by
  constructor
  · intro ok
    obtain ⟨_|⟨u,us⟩,good,eq⟩ := meaning.mp ok
    · contradiction
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp good
    obtain ⟨lo,hi,len,charge⟩ := components a.2
    rw [bytes_cons,Subfield.bytes,len] at eq
    simp only [List.cons_append,List.nil_append,List.cons.injEq] at eq
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := eq
    change u.data.length = amount _ _ at charge
    refine ⟨a.1,?_,?_⟩
    · rw [← charge,List.length_append];omega
    · rw [← charge,List.drop_left];exact image b
  · rintro ⟨nz,ok,tail⟩
    obtain ⟨xs,valid,eq⟩ := meaning.mp tail
    let item := Subfield.mk x y (rest.take (amount l h))
    have sz : item.data.length = amount l h := List.length_take_of_le ok
    obtain ⟨cap,word⟩ := Wire.leField_iff.mp (half l h)
    apply meaning.mpr
    refine ⟨item::xs,List.forall_mem_cons.mpr ⟨⟨nz,by rw [sz];exact cap⟩,valid⟩,?_⟩
    rw [bytes_cons,Subfield.bytes,sz]
    change [l,h] = Wire.little 2 (amount l h) at word
    rw [← word,← eq,List.append_assoc]
    simp [item]

end RCompress.Gzip.Subfields.Check

namespace RCompress.Gzip.Subfields.Check

def step (a : Array UInt8) (i n : Nat) : Option Nat :=
  if i+n ≤ a.size ∧ 4 ≤ n then
    let y := a[i+1]?.getD 0
    let k := amount (a[i+2]?.getD 0) (a[i+3]?.getD 0)
    if y ≠ 0 ∧ 4+k ≤ n then some k else none
  else none

def run (a : Array UInt8) (i n : Nat) : Bool :=
  if n = 0 then true else
  match step a i n with
  | none => false
  | some k => run a (i+(4+k)) (n-(4+k))
termination_by n
decreasing_by omega

def region (a : Array UInt8) (i n : Nat) :=
  decide (i+n ≤ a.size ∧ n < 65536) && run a i n

def ignore (_ : Unit) (_ : Descriptor) := ()

theorem same (a : Array UInt8) (i n : Nat) :
    step a i n = (fetch a i n).map Descriptor.length := by
  unfold step fetch amount
  split
  · dsimp only;split <;> rfl
  · rfl

theorem preserved (a : Array UInt8) (i n : Nat) :
    run a i n = (scan a ignore () i n).isSome := by
  rw [run,scan]
  split
  · rfl
  next more =>
    rw [same]
    cases fetch a i n with
    | none => rfl
    | some d => exact preserved a (i+d.width) (n-d.width)
termination_by n
decreasing_by unfold Descriptor.width;omega

theorem refinement (a : Array UInt8) (i n : Nat) :
    region a i n = (indexed a ignore () i n).isSome := by
  rw [region,preserved,indexed]
  split
  next ok => rw [decide_eq_true ok];rfl
  next bad => rw [decide_eq_false bad];rfl

theorem whole (bs : Bytes) : run bs.toArray 0 bs.length = accept bs := by
  apply Bool.eq_iff_iff.mpr
  rw [preserved,Option.isSome_iff_exists,meaning]
  constructor
  · rintro ⟨v,hit⟩
    obtain ⟨xs,ok,len,_,rest,eq⟩ := sound_scan _ _ _ _ _ hit
    simp only [List.drop_zero] at eq
    have length := congrArg List.length eq
    rw [List.length_append] at length
    have last : rest = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
    rw [last,List.append_nil] at eq
    exact ⟨_,ok,eq⟩
  · rintro ⟨xs,ok,rfl⟩
    exact ⟨_,complete_scan (i := 0) (bs := []) ok (by simp) ignore ()⟩

end RCompress.Gzip.Subfields.Check

namespace RCompress.Gzip.Subfields.Check

def reads (a : Array UInt8) (i n : Nat) : Nat :=
  if n = 0 then 0 else
  match step a i n with
  | none => if i+n ≤ a.size ∧ 4 ≤ n then 3 else 0
  | some k => 3 + reads a (i+(4+k)) (n-(4+k))
termination_by n
decreasing_by omega

theorem relation (a : Array UInt8) (i n : Nat) :
    4 * reads a i n = 3 * probes a i n := by
  rw [reads,probes]
  split
  · rfl
  next more =>
    rw [same]
    cases fetch a i n with
    | none => rw [Option.map_none];dsimp only;split <;> rfl
    | some d =>
      rw [Option.map_some]
      have h := relation a (i+d.width) (n-d.width)
      dsimp only [Descriptor.width] at h ⊢
      omega
termination_by n
decreasing_by unfold Descriptor.width;omega

theorem limit (a : Array UInt8) (i n : Nat) : reads a i n ≤ 3*(n/4) := by
  have := maximum a i n
  have := relation a i n
  omega

theorem count {xs : List Subfield} (ok : legal xs) :
    reads (bytes xs).toArray 0 (bytes xs).length = 3*xs.length := by
  have eq := relation (bytes xs).toArray 0 (bytes xs).length
  rw [exact_reads (tail := []) ok (by simp)] at eq
  omega

end RCompress.Gzip.Subfields.Check

namespace RCompress.Gzip.Subfields.Check
open Wire.Observation

def Seen (s : List Nat) (i : Nat) (bs cs : Bytes) :=
  ∀ k, i+k ∈ s → bs[k]? = cs[k]?

def Forces (s : List Nat) (i : Nat) (bs : Bytes) :=
  ∀ cs, cs.length = bs.length → Seen s i bs cs → accept cs = true

variable {s : List Nat} {i : Nat} {bs cs : Bytes}

theorem origin (ok : accept bs = true) :
    Forces s 0 bs ↔ Certificate accept bs s := by
  unfold Forces Certificate Seen Agree
  simp only [ok,Nat.zero_add]

theorem self (force : Forces s i bs) : accept bs = true :=
  force bs rfl (fun _ _ => rfl)

theorem stop (i : Nat) (s : List Nat) : Forces s i [] := by
  intro cs eq _
  rw [List.eq_nil_iff_length_eq_zero.mpr eq];exact empty

theorem discard (n : Nat) (yes : Seen s i bs cs) :
    Seen s (i+n) (bs.drop n) (cs.drop n) := by
  intro k mem
  rw [List.getElem?_drop,List.getElem?_drop]
  exact yes _ (by rw [← Nat.add_assoc];exact mem)

def Allowed (s : List Nat) (i : Nat) (l h a b : UInt8) :=
  (i+2 ∈ s → l = a) ∧ (i+3 ∈ s → h = b)

def All (s : List Nat) (i : Nat) (l h : UInt8) (body : Bytes) :=
  ∀ a b, Allowed s i l h a b →
    amount a b ≤ body.length ∧ Forces s (i+4+amount a b) (body.drop (amount a b))

theorem enough {x y l h : UInt8} (second : i+1 ∈ s) (ok : y ≠ 0)
    (jumps : All s i l h bs) : Forces s i (x::y::l::h::bs) := by
  intro data size seen
  obtain ⟨u,w,a,b,tail,rfl⟩ : ∃ u w a b tail, data = u::w::a::b::tail := by
    rcases data with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩ <;> simp_all
  have same : y = w := Option.some.inj (seen 1 second)
  have permission : Allowed s i l h a b :=
    ⟨fun mem => Option.some.inj (seen 2 mem),fun mem => Option.some.inj (seen 3 mem)⟩
  have len : tail.length = bs.length := by simpa using size
  obtain ⟨le,force⟩ := jumps a b permission
  refine (consume ..).mpr ⟨same ▸ ok,by omega,?_⟩
  exact force _ (by rw [List.length_drop,List.length_drop,len]) (discard _ (discard 4 seen))

end RCompress.Gzip.Subfields.Check

namespace RCompress.Gzip.Subfields.Check
open Wire.Observation

def controls (i : Nat) : List Subfield → List Nat
  | [] => []
  | x::xs => [i+1,i+2,i+3] ++ controls (i+x.bytes.length) xs

variable {xs : List Subfield} {s : List Nat}

theorem length (xs : List Subfield) (i : Nat) :
    (controls i xs).length = 3*xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => rw [controls,List.length_append,ih,List.length_cons];simp;omega

theorem valid (ok : legal xs) (i : Nat) (includes : controls i xs ⊆ s) :
    Forces s i (bytes xs) := by
  induction xs generalizing i with
  | nil => exact stop i s
  | cons x xs ih =>
    obtain ⟨good,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨lo,hi,word,val⟩ := components good.2
    have next := ih rest (i+x.bytes.length)
      (fun _ mem => includes (List.mem_append.mpr (Or.inr mem)))
    rw [size,← Nat.add_assoc] at next
    rw [bytes_cons,Subfield.bytes,word]
    change Forces s i (x.first::x.second::lo::hi::(x.data++bytes xs))
    apply enough (includes (by simp [controls])) good.1
    intro a b permit
    obtain ⟨l,h⟩ := permit
    rw [← l (includes (by simp [controls])),← h (includes (by simp [controls])),
      show amount lo hi = x.data.length from val.symm,List.drop_left]
    exact ⟨by rw [List.length_append];omega,next⟩

theorem upper (ok : legal xs) :
    Certificate accept (bytes xs) (controls 0 xs) ∧
      (controls 0 xs).length = reads (bytes xs).toArray 0 (bytes xs).length :=
  ⟨(origin (image ok)).mp (valid ok _ (List.Subset.refl _)),(length ..).trans (count ok).symm⟩

end RCompress.Gzip.Subfields.Check
