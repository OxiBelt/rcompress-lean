import RCompress.Formats.Gzip.GJumpModel

namespace RCompress.Gzip.Subfields.Check
open Wire.Observation

/-- Deterministic byte decision tree. A distinct tree may be chosen for
    each public input length. Queries may repeat or go out of range. -/
inductive Reader where
  | done (accept : Bool)
  | ask (index : Nat) (next : Option UInt8 → Reader)

def Reader.run : Reader → Bytes → Bool × List Nat
  | .done answer,_ => (answer,[])
  | .ask i next,bs =>
    let r := (next bs[i]?).run bs
    (r.1,i::r.2)

def Reader.Correct (p : Reader) (n : Nat) :=
  ∀ a : Bytes, a.length = n → (p.run a).1 = accept a

variable {a b : Bytes} {p : Reader} {n : Nat}

theorem stable (same : Agree (p.run a).2 a b) : p.run b = p.run a := by
  induction p with
  | done => rfl
  | ask i more ih =>
    rw [Reader.run,Reader.run]
    rw [Reader.run] at same
    have here : a[i]? = b[i]? := same _ (List.mem_cons_self ..)
    have tail : Agree ((more a[i]?).run a).2 a b :=
      fun k mem => same _ (List.mem_cons_of_mem _ mem)
    rw [← here,ih _ tail]

theorem observation (ok : p.Correct n) (size : a.length = n) :
    Certificate accept a (p.run a).2 := by
  intro b same yes
  rw [← ok b (same.trans size),← ok a size,stable yes]

def Alternative (loss : Nat) (s : List Nat) (i : Nat) (a : Bytes) :=
  ∃ xs, legal xs ∧ (bytes xs).length = a.length ∧ Seen s i a (bytes xs) ∧
    Invoice s i (3*xs.length+loss)

theorem prepend {i : Nat} {s : List Nat} (xs : Bytes)
    (eq : Seen s (i+xs.length) a b) : Seen s i (xs++a) (xs++b) := by
  intro k observed
  by_cases low : k < xs.length
  · rw [List.getElem?_append_left low,List.getElem?_append_left low]
  · have le := Nat.le_of_not_gt low
    rw [List.getElem?_append_right le,List.getElem?_append_right le]
    exact eq _ (by rwa [show i+xs.length+(k-xs.length) = i+k by omega])

end RCompress.Gzip.Subfields.Check

namespace RCompress.Gzip.Subfields.Check

variable {i : Nat} {s : List Nat} {x y l h : UInt8} {bs : Bytes}

theorem change_high {loss : Nat} (proof : Interior loss) (force : Forces s i (x::y::l::h::bs)) (free : i+3 ∉ s)
    (cap : (x::y::l::h::bs).length < 65536) : Alternative loss s i (x::y::l::h::bs) := by
  obtain ⟨xs,valid,suffix,paid⟩ := anchored proof force free cap
  let n := amount l 255
  let next := Subfield.mk x y (bs.take n)
  have bound : n ≤ bs.length :=
    (all force l 255 ⟨fun _ => rfl,fun h => False.elim (free h)⟩).1
  have size : next.data.length = n := List.length_take_of_le bound
  obtain ⟨small,word⟩ := Wire.leField_iff.mp (half l 255)
  have good : next.Valid := ⟨(forced.mp force).2.1,by rw [size];exact small⟩
  have spelling : bytes (next::xs) = x::y::l::255::bs := by
    rw [bytes_cons,Subfield.bytes,size]
    change [l,255] = Wire.little 2 n at word
    rw [← word,List.append_assoc,← suffix]
    simp only [next,n,List.take_append_drop]
    rfl
  refine ⟨next::xs,List.forall_mem_cons.mpr ⟨good,valid⟩,?_,?_,paid⟩
  · rw [spelling];rfl
  · rw [spelling]
    intro j mem
    rcases j with _|_|_|_|j <;> first | rfl | contradiction

theorem lift {loss : Nat} {x : Subfield} {xs : List Subfield} (good : x.Valid)
    (one : i+1 ∈ s) (two : payment s i x.data.length ∈ s) (three : i+3 ∈ s)
    (other : Alternative loss s (i+x.bytes.length) (bytes xs)) :
    Alternative loss s i (bytes (x::xs)) := by
  obtain ⟨ys,legal,len,same,bill⟩ := other
  refine ⟨x::ys,List.forall_mem_cons.mpr ⟨good,legal⟩,?_,?_,?_⟩
  · rw [bytes_cons,bytes_cons,List.length_append,List.length_append,len]
  · rw [bytes_cons,bytes_cons];exact prepend x.bytes same
  · rw [size,← Nat.add_assoc] at bill
    rw [List.length_cons,show 3*(ys.length+1)+loss = 3+(3*ys.length+loss) by omega]
    exact regular one two three bill

end RCompress.Gzip.Subfields.Check

namespace RCompress.Gzip.Subfields.Check
open Wire.Observation

variable {s : List Nat} {i : Nat} {xs : List Subfield}

/-- If a high byte is missing on the canonical path, take the first
    omission and send the new path to its farthest possible suffix. -/
theorem fork {loss : Nat} (proof : Interior loss) (ok : legal xs) (cap : (bytes xs).length < 65536)
    (yes : Forces s i (bytes xs)) :
    Invoice s i (3*xs.length) ∨ Alternative loss s i (bytes xs) := by
  induction xs generalizing i with
  | nil => exact Or.inl (invoice_nil s i)
  | cons x xs ih =>
    obtain ⟨good,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨lo,hi,word,val⟩ := components good.2
    have spell : bytes (x::xs) = x.first::x.second::lo::hi::(x.data++bytes xs) := by
      rw [bytes_cons,Subfield.bytes,word];rfl
    rw [spell] at yes
    by_cases seen : i+3 ∈ s
    · have eq : amount lo hi = x.data.length := val.symm
      have pay := needed yes
      rw [eq] at pay
      have tail := (all yes lo hi ⟨fun _ => rfl,fun _ => rfl⟩).2
      rw [eq,List.drop_left,Nat.add_assoc,← size] at tail
      rw [bytes_cons,List.length_append] at cap
      rcases ih rest (by omega) tail with bill|alt
      · rw [size,← Nat.add_assoc] at bill
        left
        rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
        exact regular (second yes) pay seen bill
      · exact Or.inr (lift good (second yes) pay seen alt)
    · right
      rw [spell] at cap ⊢
      exact change_high proof yes seen cap

theorem tradeoff {loss : Nat} (proof : Interior loss) {p : Reader} (valid : Subfields.valid xs)
    (ok : p.Correct (bytes xs).length)
    (save : (p.run (bytes xs)).2.length < 3*xs.length) :
    ∃ ys, Subfields.valid ys ∧ (bytes ys).length = (bytes xs).length ∧
      p.run (bytes ys) = p.run (bytes xs) ∧
      3*ys.length+loss ≤ (p.run (bytes ys)).2.length := by
  have yes := (origin (image valid.1)).mpr (observation ok rfl)
  rcases fork proof valid.1 valid.2 yes with regular|alt
  · obtain ⟨sites,nd,sub,len,_⟩ := regular
    have := nd.length_le_of_subset sub
    omega
  · obtain ⟨ys,allowed,len,agree,sites,nd,sub,cost,_⟩ := alt
    have trace : p.run (bytes ys) = p.run (bytes xs) :=
      stable (by simpa [Seen,Agree] using agree)
    refine ⟨ys,⟨allowed,by rw [len];exact valid.2⟩,len,trace,?_⟩
    rw [trace,← cost]
    exact nd.length_le_of_subset sub

theorem adversary {p : Reader} (valid : Subfields.valid xs)
    (ok : p.Correct (bytes xs).length)
    (save : (p.run (bytes xs)).2.length < 3*xs.length) :
    ∃ ys, Subfields.valid ys ∧ (bytes ys).length = (bytes xs).length ∧
      p.run (bytes ys) = p.run (bytes xs) ∧
      3*ys.length+508 ≤ (p.run (bytes ys)).2.length :=
  tradeoff elementary valid ok save

end RCompress.Gzip.Subfields.Check

namespace RCompress.Gzip.Subfields.Check

def walk (i n : Nat) : Nat → Reader
  | 0 => .done (decide (n = 0))
  | k+1 =>
    if n < 4 then .done (decide (n = 0)) else
      .ask (i+1) fun y => .ask (i+2) fun l => .ask (i+3) fun h =>
      let d := amount (l.getD 0) (h.getD 0)
      if y.getD 0 ≠ 0 ∧ 4+d ≤ n then walk (i+(4+d)) (n-(4+d)) k else .done false

theorem simulate (a : Bytes) (i n k : Nat) (inBounds : i+n ≤ a.length) (big : n ≤ k) :
    ((walk i n k).run a).1 = run a.toArray i n ∧
    ((walk i n k).run a).2.length = reads a.toArray i n := by
  induction k generalizing i n with
  | zero =>
    have h : n = 0 := by omega
    subst n;simp [walk,Reader.run,run,reads]
  | succ k ih =>
    rw [walk,run,reads]
    by_cases empty : n = 0
    · subst n;simp [Reader.run]
    rw [ite_eq_right empty,ite_eq_right empty]
    by_cases small : n < 4
    · simp [step,small,empty,Reader.run,Nat.not_le_of_gt small]
    have legal : i+n ≤ a.toArray.size ∧ 4 ≤ n := by simp;omega
    rw [ite_eq_right small,step,ite_eq_left legal]
    simp only [Reader.run,List.getElem?_toArray,List.length_cons]
    split
    next h =>
      have sub := ih (i+(4+amount (a[i+2]?.getD 0) (a[i+3]?.getD 0)))
        (n-(4+amount (a[i+2]?.getD 0) (a[i+3]?.getD 0))) (by omega) (by omega)
      simp only [sub.1,sub.2]
      constructor
      · trivial
      · omega
    next => simp [Reader.run]

def baseline (n : Nat) := walk 0 n n

theorem baseline_correct (n : Nat) : (baseline n).Correct n := by
  intro a size
  rw [baseline,(simulate a 0 n n (by omega) (Nat.le_refl _)).1,← size,whole]

theorem baseline_count {xs : List Subfield} (ok : legal xs) :
    ((baseline (bytes xs).length).run (bytes xs)).2.length = 3*xs.length :=
  (simulate _ 0 _ _ (by omega) (Nat.le_refl _)).2.trans (count ok)

theorem pareto {p : Reader} {n : Nat} (ok : p.Correct n)
    (weak : ∀ xs, Subfields.valid xs → (bytes xs).length = n →
      (p.run (bytes xs)).2.length ≤ ((baseline n).run (bytes xs)).2.length)
    (xs : List Subfield) (legal : Subfields.valid xs) (size : (bytes xs).length = n) :
    (p.run (bytes xs)).2.length = ((baseline n).run (bytes xs)).2.length := by
  refine Nat.le_antisymm (weak xs legal size) (Nat.le_of_not_gt ?_)
  subst n
  rw [baseline_count legal.1]
  intro fast
  obtain ⟨ys,valid,len,_,slow⟩ := adversary legal ok fast
  have h := weak ys valid len
  rw [← len,baseline_count valid.1] at h
  omega

end RCompress.Gzip.Subfields.Check

namespace RCompress.Gzip.Subfields.Check
open Wire.Observation

def guided (a : Array UInt8) (backup : Reader) : List Nat → Reader
  | [] => .done true
  | i::is => .ask i fun x => if x = a[i]? then guided a backup is else backup

theorem follows {s : List Nat} {a b : Bytes} (backup : Reader) (eq : Agree s a b) :
    (guided a.toArray backup s).run b = (true,s) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [guided,Reader.run,List.getElem?_toArray,ite_eq_left (eq i (List.mem_cons_self ..)).symm,
      ih (fun j mem => eq j (List.mem_cons_of_mem _ mem))]

theorem fallback {s : List Nat} {a b : Bytes} (backup : Reader) (diff : ¬Agree s a b) :
    ((guided a.toArray backup s).run b).1 = (backup.run b).1 := by
  induction s with
  | nil => exact False.elim (diff (by simp [Agree]))
  | cons i s ih =>
    rw [guided,Reader.run,List.getElem?_toArray]
    split
    next here =>
      apply ih
      intro good
      apply diff
      intro j hit
      rcases List.mem_cons.mp hit with rfl|mem
      · exact here.symm
      · exact good _ mem
    next => rfl

theorem targeted {a : Bytes} {s : List Nat} (accepted : accept a = true)
    (cert : Certificate accept a s) :
    (guided a.toArray (baseline a.length) s).Correct a.length := by
  intro b size
  by_cases agree : Agree s a b
  · rw [follows _ agree,cert b size agree,accepted]
  · rw [fallback _ agree,baseline_correct _ _ size]

def greedy (n : Nat) := guided (sample n).toArray (baseline (4*n)) (visible n)

theorem correct (n : Nat) : (greedy n).Correct (4*n) := by
  have h := targeted (sufficient _ _ (dense n)) (certificate (dense n))
  rwa [(dense n).size] at h

theorem measured (n : Nat) : ((greedy n).run (sample n)).2.length = 3*n-(n-16320) := by
  rw [greedy,follows _ (fun _ _ => rfl),count_visible]

def play (bs : Array UInt8) : Reader → Nat → Bool × Nat
  | .done result,count => (result,count)
  | .ask i next,count => play bs (next bs[i]?) (count+1)

theorem measured_play (bs : Bytes) (p : Reader) (count : Nat) :
    play bs.toArray p count = ((p.run bs).1,count+(p.run bs).2.length) := by
  induction p generalizing count with
  | done => simp [play,Reader.run]
  | ask i next ih =>
    rw [play,List.getElem?_toArray,ih,Reader.run]
    simp [Nat.add_assoc,Nat.add_comm]

end RCompress.Gzip.Subfields.Check
