import RCompress.Core.ByteObservation
import RCompress.Formats.Gzip.ExtraWriter

namespace RCompress.Gzip.Subfields
open Wire

structure Descriptor where
  first : UInt8
  second : UInt8
  length : Nat
  deriving BEq, DecidableEq, Repr

def project (x : Subfield) : Descriptor := ⟨x.first,x.second,x.data.length⟩

def Descriptor.width (x : Descriptor) := 4+x.length

def fetch (a : Array UInt8) (i n : Nat) : Option Descriptor :=
  if i+n ≤ a.size ∧ 4 ≤ n then
    let x := a[i]?.getD 0
    let y := a[i+1]?.getD 0
    let k := (a[i+2]?.getD 0).toNat + 256*(a[i+3]?.getD 0).toNat
    if y ≠ 0 ∧ 4+k ≤ n then some ⟨x,y,k⟩ else none
  else none

def probe (n : Nat) : Bytes → Option Descriptor
  | x::y::l::h::bs =>
    let k := l.toNat+256*h.toNat
    if y ≠ 0 ∧ 4+k ≤ n ∧ n ≤ bs.length+4 then some ⟨x,y,k⟩ else none
  | _ => none

theorem index_eq (a : Array UInt8) (i n : Nat) :
    fetch a i n = probe n (a.toList.drop i) := by
  have eq (j : Nat) : a[i+j]? = (a.toList.drop i)[j]? := by simp [List.getElem?_drop]
  have len : (a.toList.drop i).length = a.size-i := by simp
  rw [fetch,show a[i]? = (a.toList.drop i)[0]? from eq 0,eq 1,eq 2,eq 3]
  generalize a.toList.drop i = items at len ⊢
  rcases items with _|⟨x,_|⟨y,_|⟨l,_|⟨h,bs⟩⟩⟩⟩ <;>
    simp only [List.length_cons,List.length_nil] at len <;>
    simp [probe] <;> grind

theorem half (x y : UInt8) :
    LEField 2 (x.toNat+256*y.toNat) [x,y] :=
  ⟨rfl,by simp [unpack_cons,value_append]⟩

theorem components {n : Nat} (fit : n < 65536) :
    ∃ x y : UInt8, little 2 n = [x,y] ∧ n = x.toNat+256*y.toNat := by
  have sz := little_length 2 n
  have field : LEField 2 n (little 2 n) := leField_iff.mpr ⟨fit,rfl⟩
  generalize little 2 n = items at sz field ⊢
  rcases items with _|⟨x,_|⟨y,_|⟨z,zs⟩⟩⟩ <;> simp at sz
  exact ⟨x,y,rfl,field.2.symm.trans (half x y).2⟩

variable {n i : Nat} {x : Subfield} {s : Descriptor} {a : Array UInt8} {data tail : Bytes}

theorem found (got : probe n data = some s) :
    ∃ x : Subfield, x.Valid ∧ s = project x ∧ s.width ≤ n ∧
      ∃ tail, data = x.bytes++tail := by
  unfold probe at got
  split at got
  next first second l h bs =>
    dsimp only at got
    split at got
    next ok =>
      cases got
      obtain ⟨id,fits,space⟩ := ok
      let d := l.toNat+256*h.toNat
      obtain ⟨bound,wire⟩ := leField_iff.mp (half l h)
      have len : (bs.take d).length = d := List.length_take_of_le (by dsimp [d];omega)
      refine ⟨⟨first,second,bs.take d⟩,⟨id,by rw [len];exact bound⟩,?_,fits,bs.drop d,?_⟩
      · simp [project,len,d]
      · change _ = first::second::(little 2 (bs.take d).length++bs.take d++bs.drop d)
        rw [len,show d = l.toNat+256*h.toNat from rfl,← wire,List.append_assoc,
          List.take_append_drop]
        rfl
    next => contradiction
  next => contradiction

theorem peek (ok : x.Valid) (room : (project x).width ≤ n)
    (complete : n ≤ (x.bytes++tail).length) :
    probe n (x.bytes++tail) = some (project x) := by
  obtain ⟨lo,hi,eq,val⟩ := components ok.2
  rw [List.length_append,size] at complete
  change 4+x.data.length ≤ n at room
  rw [Subfield.bytes,eq]
  change probe n (x.first::x.second::lo::hi::(x.data++tail)) = _
  rw [probe]
  rw [← val,ite_eq_left ⟨ok.1,room,by rw [List.length_append];omega⟩]
  rfl

end RCompress.Gzip.Subfields

namespace RCompress.Gzip.Subfields

variable {α : Type}

/-- Four indexed octet requests per visited descriptor. Each field
    jumps directly to the next identifier, without reading its data. -/
def scan (a : Array UInt8) (f : α → Descriptor → α) (z : α) (i n : Nat) : Option α :=
  if n = 0 then some z else
    match fetch a i n with
    | none => none
    | some d => scan a f (f z d) (i+d.width) (n-d.width)
termination_by n
decreasing_by unfold Descriptor.width;omega

variable {n i : Nat} {a : Array UInt8} {f : α → Descriptor → α}
  {z v : α} {xs : List Subfield} {bs : Bytes} {x : Subfield}

theorem advance (front : a.toList.drop i = x.bytes++bs) :
    a.toList.drop (i+(project x).width) = bs := by
  have eq : (project x).width = x.bytes.length := (size x).symm
  rw [← List.drop_drop,front,eq,List.drop_left]

theorem sound_scan (a : Array UInt8) (f : α → Descriptor → α) (z : α) (i n : Nat)
    (hit : scan a f z i n = some v) :
    ∃ xs, legal xs ∧ (bytes xs).length = n ∧
      v = (xs.map project).foldl f z ∧ ∃ tail, a.toList.drop i = bytes xs++tail := by
  rw [scan] at hit
  split at hit
  next empty =>
    subst n;cases hit;exact ⟨[],by simp [legal],rfl,rfl,_,rfl⟩
  next ne =>
    split at hit
    next => contradiction
    next d lookup =>
      obtain ⟨xs,good,len,eq,tail,rest⟩ := sound_scan _ _ _ _ _ hit
      rw [index_eq] at lookup
      obtain ⟨x,ok,rfl,room,r,front⟩ := found lookup
      rw [advance front] at rest
      refine ⟨x::xs,List.forall_mem_cons.mpr ⟨ok,good⟩,?_,eq,tail,?_⟩
      · rw [bytes_cons,List.length_append,len,show x.bytes.length = (project x).width from size x]
        omega
      · rw [front,rest,bytes_cons,List.append_assoc]
termination_by n
decreasing_by unfold Descriptor.width;omega

theorem complete_scan (ok : legal xs) (front : a.toList.drop i = bytes xs++bs)
    (f : α → Descriptor → α) (z : α) :
    scan a f z i (bytes xs).length = some ((xs.map project).foldl f z) := by
  induction xs generalizing i z with
  | nil => rw [scan];rfl
  | cons x xs ih =>
    obtain ⟨valid,rest⟩ := List.forall_mem_cons.mp ok
    rw [bytes_cons,List.append_assoc] at front
    have len : (bytes (x::xs)).length = (project x).width+(bytes xs).length := by
      rw [bytes_cons,List.length_append,size];rfl
    have look : fetch a i (bytes (x::xs)).length = some (project x) := by
      rw [index_eq,front]
      apply peek valid
      · rw [len];omega
      · rw [bytes_cons,List.length_append,List.length_append,List.length_append];omega
    rw [scan,ite_eq_right (by rw [len];unfold Descriptor.width;omega),look]
    dsimp only
    rw [len,Nat.add_sub_cancel_left,ih rest (advance front)]
    rfl

def indexed (a : Array UInt8) (f : α → Descriptor → α) (z : α) (i n : Nat) :=
  if i+n ≤ a.size ∧ n < 65536 then scan a f z i n else none

theorem index_iff :
    indexed a f z i n = some v ↔ i ≤ a.size ∧
      ∃ xs, valid xs ∧ (bytes xs).length = n ∧
        v = (xs.map project).foldl f z ∧ ∃ tail, a.toList.drop i = bytes xs++tail := by
  constructor
  · intro ok
    rw [indexed] at ok
    split at ok
    next room =>
      obtain ⟨ys,good,len,eq,rest⟩ := sound_scan _ _ _ _ _ ok
      exact ⟨by omega,ys,⟨good,by omega⟩,len,eq,rest⟩
    next => contradiction
  · rintro ⟨pos,xs,⟨good,size⟩,rfl,rfl,tail,eq⟩
    have len := congrArg List.length eq
    rw [List.length_drop,Array.length_toList,List.length_append] at len
    rw [indexed,ite_eq_left ⟨by omega,size⟩]
    exact complete_scan good eq f z

end RCompress.Gzip.Subfields

namespace RCompress.Gzip.Subfields
variable {α : Type}

/-- Count the four index probes in fetch whether the descriptor
    passes validation or fails. No reads precede the bounds test. -/
def probes (a : Array UInt8) (i n : Nat) : Nat :=
  if n = 0 then 0 else
    match fetch a i n with
    | none => if i+n ≤ a.size ∧ 4 ≤ n then 4 else 0
    | some d => 4+probes a (i+d.width) (n-d.width)
termination_by n
decreasing_by unfold Descriptor.width;omega

theorem maximum (a : Array UInt8) (i n : Nat) : probes a i n ≤ 4*(n/4) := by
  rw [probes]
  split
  · omega
  · split
    next => split <;> omega
    next d hit =>
      have recBound := maximum a (i+d.width) (n-d.width)
      rw [index_eq] at hit
      obtain ⟨_,_,_,room,_⟩ := found hit
      unfold Descriptor.width at *
      omega
termination_by n
decreasing_by unfold Descriptor.width;omega

theorem exact_reads {xs : List Subfield} {a : Array UInt8} {i : Nat} {tail : Bytes}
    (ok : legal xs) (front : a.toList.drop i = bytes xs++tail) :
    probes a i (bytes xs).length = 4*xs.length := by
  induction xs generalizing i with
  | nil => rw [probes];rfl
  | cons x xs ih =>
    obtain ⟨good,rest⟩ := List.forall_mem_cons.mp ok
    rw [bytes_cons,List.append_assoc] at front
    have len : (bytes (x::xs)).length = (project x).width+(bytes xs).length := by
      rw [bytes_cons,List.length_append,size];rfl
    have seen : fetch a i (bytes (x::xs)).length = some (project x) := by
      rw [index_eq,front]
      apply peek good
      · rw [len];omega
      · rw [bytes_cons,List.length_append,List.length_append,List.length_append];omega
    rw [probes,ite_eq_right (by rw [len];unfold Descriptor.width;omega),seen]
    dsimp only
    rw [len,Nat.add_sub_cancel_left,ih rest (advance front),List.length_cons]
    omega

theorem spared {a : Array UInt8} {i n : Nat} {f : α → Descriptor → α} {z v : α}
    (ok : indexed a f z i n = some v) :
    ∃ xs, valid xs ∧ v = (xs.map project).foldl f z ∧ probes a i n+mass xs = n := by
  obtain ⟨_,xs,good,rfl,rfl,_,front⟩ := index_iff.mp ok
  exact ⟨_,good,rfl,by rw [exact_reads good.1 front];exact (account xs).symm⟩

end RCompress.Gzip.Subfields
