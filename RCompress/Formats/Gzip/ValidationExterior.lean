import RCompress.Formats.Gzip.ValidationSwitch

namespace RCompress.Gzip.Subfields.Check.General

/-- High length byte of every record in the indicated prefix is observed. -/
def Checked (s : List Nat) (base : Nat) (ps : List Subfield) :=
  ∀ (left : List Subfield) f right, ps = left++f::right →
    base+(bytes left).length+3 ∈ s

variable {s : List Nat} {base i d n k : Nat}

theorem pass {x : Subfield} {ps : List Subfield} (all : Checked s base (x::ps)) :
    base+3 ∈ s ∧ Checked s (base+x.bytes.length) ps := by
  refine ⟨all [] x ps rfl,?_⟩
  intro left f right eq
  have h := all (x::left) f right (by rw [eq];rfl)
  rw [bytes_cons,List.length_append,← Nat.add_assoc] at h
  exact h

theorem deposit (whereAt : base+4+n ≤ i ∨ (base = i ∧ n = d))
    (one : base+1 ∈ s) (two : payment s base n ∈ s) (three : base+3 ∈ s)
    (rest : Invoice (outside i d s) (base+4+n) k) :
    Invoice (outside i d s) base (3+k) := by
  have zero : base ≤ i := by omega
  have low : base+2 ∈ outside i d s ↔ base+2 ∈ s := kept (by omega)
  have eq : payment (outside i d s) base n = payment s base n := by
    simp only [payment,low]
  have le : payment s base n ≤ i+4 ∨ i+4+d ≤ payment s base n := by
    rcases alternatives s base n with a|a|a <;> omega
  apply regular ((kept (by omega)).mpr one) _ ((kept (by omega)).mpr three) rest
  rw [eq]
  exact (kept le).mpr two

theorem after (tail : Invoice s (i+4+d) k) :
    Invoice (outside i d s) (i+4+d) k := by
  obtain ⟨xs,nd,sub,len,live⟩ := tail
  exact ⟨xs,nd,fun j mem => (kept (.inr (Nat.le_of_lt (live j mem).1))).mpr (sub mem),
    len,live⟩

end RCompress.Gzip.Subfields.Check.General

namespace RCompress.Gzip.Subfields.Check.General

variable {s : List Nat} {base : Nat} {ps ys : List Subfield} {g : Subfield}

theorem exterior_cost (ok : Subfields.valid (ps++g::ys))
    (yes : Forces s base (bytes (ps++g::ys))) (head : Checked s base ps)
    (observed : base+(bytes ps).length+3 ∈ s) (long : 65280 ≤ g.data.length) :
    Invoice (outside (base+(bytes ps).length) g.data.length s) base
      (3*(ps++g::ys).length) := by
  induction ps generalizing base with
  | nil =>
    rw [List.nil_append] at ok yes ⊢
    have legal := List.forall_mem_cons.mp ok.1
    obtain ⟨one,two,rest⟩ := descend legal.1 yes
    have small : (bytes ys).length < 65284 := by
      have budget := ok.2
      rw [bytes_cons,List.length_append,size] at budget
      omega
    have tail := small_invoice legal.2 rest small
    rw [size,← Nat.add_assoc] at tail
    change Invoice (outside base g.data.length s) base (3*(g::ys).length)
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact deposit (.inr ⟨rfl,rfl⟩) one two observed (after tail)
  | cons x ps ih =>
    rw [List.cons_append] at ok yes ⊢
    obtain ⟨good,other⟩ := List.forall_mem_cons.mp ok.1
    obtain ⟨one,two,rest⟩ := descend good yes
    obtain ⟨first,checked⟩ := pass head
    have limit := ok.2
    rw [bytes_cons,List.length_append] at limit
    rw [bytes_cons,List.length_append,← Nat.add_assoc] at observed ⊢
    have tail := ih ⟨other,by omega⟩ rest checked observed
    rw [size,← Nat.add_assoc] at tail ⊢
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (3*_)]
    exact deposit (.inl (Nat.le_add_right ..)) one two first tail

theorem all_charges (ok : legal ps) (yes : Forces s base (bytes ps)) (head : Checked s base ps) :
    Invoice s base (3*ps.length) := by
  induction ps generalizing base with
  | nil => exact invoice_nil _ _
  | cons x ps ih =>
    obtain ⟨good,other⟩ := List.forall_mem_cons.mp ok
    obtain ⟨one,two,rest⟩ := descend good yes
    obtain ⟨first,checked⟩ := pass head
    have tail := ih other rest checked
    rw [size,← Nat.add_assoc] at tail
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact regular one two first tail

end RCompress.Gzip.Subfields.Check.General

namespace RCompress.Gzip.Subfields.Check.General

theorem combined {ps ys : List Subfield} {g : Subfield} {s : List Nat}
    (ok : Subfields.valid (ps++g::ys))
    (yes : Forces s 0 (bytes (ps++g::ys))) (head : Checked s 0 ps)
    (observed : (bytes ps).length+3 ∈ s) (long : 65280 ≤ g.data.length) :
    3*(ps++g::ys).length + charge (bytes ps).length g.data.length s ≤ s.length := by
  have h := exterior_cost ok yes head (by rwa [Nat.zero_add]) long
  rw [Nat.zero_add] at h
  obtain ⟨_,nd,sub,len,_⟩ := h
  have lower := nd.length_le_of_subset sub
  have eq := account (bytes ps).length g.data.length s
  omega

end RCompress.Gzip.Subfields.Check.General
