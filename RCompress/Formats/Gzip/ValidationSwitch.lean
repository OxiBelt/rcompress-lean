import RCompress.Formats.Gzip.ValidationPrefix

namespace RCompress.Gzip.Subfields.Check.General
open Wire.Observation

theorem append (xs ys : List Subfield) : bytes (xs++ys) = bytes xs ++ bytes ys := by
  exact List.flatMap_append

theorem headed {f : Subfield} (ok : f.Valid) (xs : List Subfield) :
    ∃ l h, amount l h = f.data.length ∧
    bytes (f::xs) = f.first :: f.second :: l :: h :: (f.data ++ bytes xs) := by
  obtain ⟨lo,hi,word,val⟩ := components ok.2
  exact ⟨lo,hi,val.symm,by rw [bytes_cons,Subfield.bytes,word];rfl⟩

variable {i : Nat} {s : List Nat} {f : Subfield} {xs : List Subfield}

theorem descend (ok : f.Valid) (yes : Forces s i (bytes (f::xs))) :
    i+1 ∈ s ∧ payment s i f.data.length ∈ s ∧
    Forces s (i+f.bytes.length) (bytes xs) := by
  obtain ⟨l,h,n,eq⟩ := headed ok xs
  rw [eq] at yes
  have pay := needed yes
  have low := (Check.all yes l h ⟨fun _ => rfl,fun _ => rfl⟩).2
  rw [n] at pay
  rw [n,List.drop_left,Nat.add_assoc,← size] at low
  exact ⟨second yes,pay,low⟩

theorem descend_many {ps : List Subfield} (ok : legal ps)
    (yes : Forces s i (bytes (ps++xs))) : Forces s (i+(bytes ps).length) (bytes xs) := by
  induction ps generalizing i with
  | nil => exact yes
  | cons f ps ih =>
    obtain ⟨well,rest⟩ := List.forall_mem_cons.mp ok
    rw [bytes_cons,List.length_append,← Nat.add_assoc]
    exact ih rest (descend well yes).2.2

theorem observe {p : Reader} {ps : List Subfield} (ok : legal (ps++xs))
    (valid : p.Correct (bytes (ps++xs)).length) :
    Forces (p.run (bytes (ps++xs))).2 (bytes ps).length (bytes xs) := by
  have h := (origin (image ok)).mpr (observation valid rfl)
  have le := (List.forall_mem_append.mp ok).1
  simpa using descend_many le h

theorem same_after (ps : List Subfield) {a b : Bytes} (h : Seen s (bytes ps).length a b) :
    Agree s (bytes ps++a) (bytes ps++b) := by
  have prep := prepend (i := 0) (s := s) (bytes ps) (a := a) (b := b)
    (by rwa [Nat.zero_add])
  simpa [Agree,Seen] using prep

end RCompress.Gzip.Subfields.Check.General

namespace RCompress.Gzip.Subfields.Check.General

variable {s pre : List Nat} {x y l h : UInt8} {bs : Bytes} {i : Nat}

theorem disrupted (low : charge i (amount l 255) pre < 765) (skip : i+3 ∉ pre)
    (limit : (x::y::l::h::bs).length < 65536) :
    ∃ h' data, (data : Bytes).length = bs.length ∧ accept (x::y::l::h'::data) ≠ true ∧
      Seen pre i (x::y::l::h::bs) (x::y::l::255::data) ∧
      data.drop (amount l 255) = bs.drop (amount l 255) := by
  obtain ⟨candidate,size,bad,same,fixed⟩ := opponent skip low limit
  have e0 := fixed 0 (by decide) (.inl (by decide))
  have e1 := fixed 1 (by decide) (.inl (by decide))
  have e2 := fixed 2 (by decide) (.inl (by decide))
  rcases candidate with _|⟨a,_|⟨b,_|⟨c,_|⟨d,data⟩⟩⟩⟩ <;>
    first | (simp at size;done) | skip
  simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at e0 e1 e2
  subst a;subst b;subst c
  refine ⟨d,data,by simpa using size,bad,?_,?_⟩
  · intro j mem
    rw [same j mem]
    rcases j with _|_|_|_|j <;> first | rfl | contradiction
  · apply List.ext_getElem?
    intro k
    have eq := fixed (amount l 255+k+4) (by omega) (.inr (by omega))
    rw [List.getElem?_drop,List.getElem?_drop]
    exact eq.symm

theorem switched (yes : Forces s i (x::y::l::h::bs)) (free : i+3 ∉ s)
    (limit : (x::y::l::h::bs).length < 65536)
    (low : charge i (amount l 255) pre < 765) (skip : i+3 ∉ pre) :
    ∃ g ys, legal (g::ys) ∧ g.data.length = amount l 255 ∧
      (bytes (g::ys)).length = (x::y::l::h::bs).length ∧
      Seen pre i (x::y::l::h::bs) (bytes (g::ys)) ∧
      ∀ q, Forces q i (bytes (g::ys)) → i+3 ∈ q := by
  obtain ⟨desc,data,len,no,agree,after⟩ := disrupted low skip limit
  obtain ⟨bound,post⟩ := Check.all yes l 255 ⟨fun _ => rfl,fun e => False.elim (free e)⟩
  obtain ⟨ys,legalTail,field⟩ := meaning.mp (self post)
  let g := Subfield.mk x y (data.take (amount l 255))
  have fit : g.data.length = amount l 255 := List.length_take_of_le (by omega)
  obtain ⟨small,word⟩ := Wire.leField_iff.mp (half l 255)
  have ok : g.Valid := ⟨(forced.mp yes).2.1,by rw [fit];exact small⟩
  have spell : bytes (g::ys) = x::y::l::255::data := by
    rw [bytes_cons,Subfield.bytes,fit]
    change [l,255] = Wire.little 2 (amount l 255) at word
    rw [← word,List.append_assoc,← field,← after]
    simp only [g,List.take_append_drop]
    rfl
  refine ⟨g,ys,List.forall_mem_cons.mpr ⟨ok,legalTail⟩,fit,by simp [spell,len],
    by rwa [spell],?_⟩
  intro q force
  rw [spell] at force
  by_cases seen : i+3 ∈ q
  · exact seen
  apply False.elim
  apply no
  apply force (x::y::l::desc::data) rfl
  intro j hit
  rcases j with _|_|_|_|j <;> first | rfl | contradiction

end RCompress.Gzip.Subfields.Check.General

namespace RCompress.Gzip.Subfields.Check.General
open Wire.Observation

theorem flip {p : Reader} {ps xs : List Subfield} {f : Subfield}
    (ok : Subfields.valid (ps++f::xs)) (correct : p.Correct (bytes (ps++f::xs)).length)
    (skip : (bytes ps).length+3 ∉ (p.run (bytes (ps++f::xs))).2) :
    ∃ g ys, Subfields.valid (ps++g::ys) ∧
      (bytes (ps++g::ys)).length = (bytes (ps++f::xs)).length ∧ 65280 ≤ g.data.length ∧
      (bytes ps).length+3 ∈ (p.run (bytes (ps++g::ys))).2 ∧
      765 ≤ charge (bytes ps).length g.data.length (p.run (bytes (ps++g::ys))).2 := by
  obtain ⟨head,rest⟩ := List.forall_mem_append.mp ok.1
  have first := (List.forall_mem_cons.mp rest).1
  obtain ⟨l,h,_,wire⟩ := headed first xs
  have force := observe ok.1 correct
  have bound : (bytes (f::xs)).length < 65536 := by
    have total := ok.2
    rw [append,List.length_append] at total
    omega
  rw [wire] at force bound
  have many := visits force skip bound
  obtain ⟨pre,j,post,trace,price,inside⟩ := cut (n := 764) many
  have missed : (bytes ps).length+3 ∉ pre :=
    fun hit => skip (by rw [trace];exact List.mem_append.mpr (.inl hit))
  obtain ⟨g,ys,legal,amount_eq,len,agree,pay⟩ :=
    switched force skip bound (by rw [price];decide) missed
  have equal : (bytes (ps++g::ys)).length = (bytes (ps++f::xs)).length := by
    rw [append,append,List.length_append,List.length_append,len,wire]
  have valid : Subfields.valid (ps++g::ys) :=
    ⟨List.forall_mem_append.mpr ⟨head,legal⟩,by rw [equal];exact ok.2⟩
  have preserved : Agree pre (bytes (ps++f::xs)) (bytes (ps++g::ys)) := by
    rw [append,append]
    apply same_after
    rwa [wire]
  have step := transfer trace preserved inside
  have high := pay _ (observe valid.1 (by rw [equal];exact correct))
  refine ⟨g,ys,valid,equal,?_,high,?_⟩
  · rw [amount_eq,amount,show (255:UInt8).toNat = 255 from rfl];omega
  · rw [amount_eq];rw [price] at step;exact step

end RCompress.Gzip.Subfields.Check.General
