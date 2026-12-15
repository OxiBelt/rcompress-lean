import RCompress.Formats.Gzip.ValidationBounds

namespace RCompress.Gzip.Subfields.Check

def nextAt (i : Nat) (l : UInt8) (k : Nat) := i+4+l.toNat+256*k

def mustSee (i : Nat) (l : UInt8) :=
  (List.range 255).map (fun k => nextAt i l k+1) ++
  (List.range 254).map (fun k => nextAt i l (k+1)+3)

theorem counted (i : Nat) (l : UInt8) : (mustSee i l).length = 509 := by
  simp [mustSee]

theorem next_eq (i : Nat) (l h : UInt8) :
    nextAt i l h.toNat = i+4+amount l h := by unfold nextAt amount;omega

theorem in_target {j i : Nat} {l : UInt8} (h : j ∈ mustSee i l) :
    i+4 < j ∧ j < nextAt i l 255 := by
  simp only [mustSee,List.mem_append,List.mem_map,List.mem_range] at h
  rcases h with ⟨k,small,rfl⟩|⟨k,small,rfl⟩ <;> unfold nextAt <;> omega

theorem distinct (i : Nat) (l : UInt8) : (mustSee i l).Nodup := by
  rw [mustSee,List.nodup_append]
  constructor
  · exact List.pairwise_map.mpr (List.nodup_range.imp (fun h eq =>
      h (by unfold nextAt at eq;omega)))
  constructor
  · exact List.pairwise_map.mpr (List.nodup_range.imp (fun h eq =>
      h (by unfold nextAt at eq;omega)))
  · intro j first k last eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp first
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp last
    unfold nextAt at eq;omega

end RCompress.Gzip.Subfields.Check

namespace RCompress.Gzip.Subfields.Check

variable {s : List Nat} {i : Nat} {x y l h : UInt8} {bs : Bytes}

theorem short_high (yes : Forces s i bs) (live : 0 < bs.length) (small : bs.length < 65284) :
    i+3 ∈ s := by
  have le : 4 ≤ bs.length :=
    (positive (self yes)).resolve_left (by intro h;rw [h] at live;contradiction)
  rcases bs with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩ <;> first | (simp at le;done) | skip
  apply Classical.byContradiction
  intro free
  have := high yes free
  simp only [List.length_cons] at small
  omega

theorem landing (yes : Forces s i (x::y::l::h::bs)) (free : i+3 ∉ s)
    {k : Nat} (early : k < 255) :
    Forces s (nextAt i l k) (bs.drop (l.toNat+256*k)) ∧
    0 < (bs.drop (l.toNat+256*k)).length := by
  have need := high yes free
  have alt := (all yes l (UInt8.ofNat k) ⟨fun _ => rfl,fun h => False.elim (free h)⟩).2
  rw [amount,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega : k < 2^8),
    ← Nat.add_assoc] at alt
  exact ⟨alt,by rw [List.length_drop];omega⟩

theorem mandatory (yes : Forces s i (x::y::l::h::bs)) (free : i+3 ∉ s)
    (cap : (x::y::l::h::bs).length < 65536) :
    mustSee i l ⊆ s := by
  intro j mem
  simp only [mustSee,List.mem_append,List.mem_map,List.mem_range] at mem
  rcases mem with ⟨k,lt,rfl⟩|⟨k,lt,rfl⟩
  · obtain ⟨force,nonempty⟩ := landing yes free lt
    exact nonempty_second force nonempty
  · obtain ⟨force,nonempty⟩ := landing yes free (show k+1 < 255 by omega)
    apply short_high force nonempty
    simp only [List.length_cons] at cap
    rw [List.length_drop]
    omega

end RCompress.Gzip.Subfields.Check

namespace RCompress.Gzip.Subfields.Check

def Invoice (s : List Nat) (i n : Nat) :=
  ∃ sites : List Nat, sites.Nodup ∧ sites ⊆ s ∧ sites.length = n ∧
    ∀ j ∈ sites, i < j ∧ j ≠ i+4

theorem invoice_nil (s : List Nat) (i : Nat) : Invoice s i 0 :=
  ⟨[],.nil,List.nil_subset _,rfl,by simp⟩

variable {s sites : List Nat} {i n k : Nat}

theorem combine (one : i+1 ∈ s) (two : payment s i n ∈ s)
    (all : sites ⊆ s) (nd : sites.Nodup)
    (room : ∀ j ∈ sites, i+2 < j ∧ j < i+4+n ∧ j ≠ i+4)
    (tail : Invoice s (i+4+n) k) :
    Invoice s i (2+sites.length+k) := by
  obtain ⟨t,unique,present,count,space⟩ := tail
  have pay := alternatives s i n
  have separate : (sites ++ t).Nodup := by
    refine List.nodup_append.mpr ⟨nd,unique,?_⟩
    intro x left y right
    have := room _ left
    have := space _ right
    omega
  have free (j : Nat) (hit : j ∈ sites++t) :
      i+2 < j ∧ payment s i n ≠ j ∧ j ≠ i+4 := by
    rcases List.mem_append.mp hit with a|b
    · have := room _ a;omega
    · have := space _ b;omega
  refine ⟨(i+1)::payment s i n::(sites++t),?_,?_,?_,?_⟩
  · rw [List.nodup_cons,List.nodup_cons]
    refine ⟨?_,?_,separate⟩
    · intro hit
      rcases List.mem_cons.mp hit with eq|here
      · omega
      · have := free _ here;omega
    · intro hit;exact (free _ hit).2.1 rfl
  · intro j mem
    simp only [List.mem_cons,List.mem_append] at mem
    rcases mem with rfl|rfl|a|b
    · exact one
    · exact two
    · exact all a
    · exact present b
  · rw [List.length_cons,List.length_cons,List.length_append,count];omega
  · intro j mem
    simp only [List.mem_cons] at mem
    rcases mem with eq|eq|rest
    · omega
    · omega
    · have := free j rest;omega

end RCompress.Gzip.Subfields.Check

namespace RCompress.Gzip.Subfields.Check

variable {s : List Nat} {i : Nat} {x y l h : UInt8} {bs : Bytes}

theorem regular {n : Nat} (one : i+1 ∈ s) (two : payment s i n ∈ s)
    (three : i+3 ∈ s) {k : Nat} (tail : Invoice s (i+4+n) k) :
    Invoice s i (3+k) := by
  have oneMore : [i+3] ⊆ s := by simpa
  exact combine one two oneMore (by simp) (by intro j hit;simp at hit;omega) tail

theorem small_invoice {xs : List Subfield} (ok : legal xs) (yes : Forces s i (bytes xs))
    (size : (bytes xs).length < 65284) : Invoice s i (3*xs.length) := by
  have len := paid s i xs
  have cap := (missed xs).1
  exact ⟨_,unique s i xs,included ok yes,by omega,fun _ hit => later_bound hit⟩

/-- A lower bound on paid sites strictly inside the alternative jump. -/
def Interior (loss : Nat) : Prop :=
  ∀ {s : List Nat} {i : Nat} {x y l h : UInt8} {bs : Bytes},
    Forces s i (x::y::l::h::bs) → i+3 ∉ s → (x::y::l::h::bs).length < 65536 →
      ∃ sites : List Nat, sites.Nodup ∧ sites ⊆ s ∧ sites.length = loss+1 ∧
        ∀ j ∈ sites, i+4 < j ∧ j < nextAt i l 255

theorem elementary : Interior 508 := by
  intro s i x y l h bs yes free limit
  exact ⟨_,distinct i l,mandatory yes free limit,counted i l,fun _ => in_target⟩

theorem anchored {loss : Nat} (proof : Interior loss) (yes : Forces s i (x::y::l::h::bs)) (free : i+3 ∉ s)
    (limit : (x::y::l::h::bs).length < 65536) :
    ∃ xs, legal xs ∧ bs.drop (amount l 255) = bytes xs ∧
      Invoice s i (3*(xs.length+1)+loss) := by
  have target := (all yes l 255 ⟨fun _ => rfl,fun h => False.elim (free h)⟩).2
  obtain ⟨xs,ok,eq⟩ := meaning.mp (self target)
  have pay : payment s i (amount l 255) ∈ s := by
    have alt : Forces s i (x::y::l::255::bs) := by
      intro cs len observed
      apply yes cs (by exact len)
      intro j mem
      have := observed _ mem
      rcases j with _|_|_|_|j <;> first | exact this | contradiction
    exact needed alt
  have jump : nextAt i l 255 = i+4+amount l 255 := next_eq i l 255
  have short : (bytes xs).length < 65284 := by
    rw [← eq,List.length_drop,amount,show (255:UInt8).toNat = 255 by rfl]
    simp only [List.length_cons] at limit
    omega
  rw [eq] at target
  obtain ⟨sites,nd,sub,charge,atSite⟩ := proof yes free limit
  have paid := combine (second yes) pay sub nd
    (fun j mem => by have := atSite j mem;omega) (small_invoice ok target short)
  rw [charge] at paid
  refine ⟨xs,ok,eq,?_⟩
  rwa [show 3*(xs.length+1)+loss = 2+(loss+1)+3*xs.length by omega]

end RCompress.Gzip.Subfields.Check
