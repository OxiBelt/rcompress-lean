import RCompress.Algorithms.HeaderCandidates

namespace RCompress.Deflate.Describe
open RCompress.Deflate.Dynamic

structure Quote where
  price : Nat
  commands : List Run
  deriving Repr, DecidableEq, BEq, Inhabited

def zero : Quote := ⟨0,[]⟩
def Quote.cons (x : Quote) (p : Prices) (r : Run) :=
  Quote.mk (charge p r + x.price) (r::x.commands)

structure Best (p : Prices) (prev : Option Nat) (xs : List Nat) (result : Option Quote) : Prop where
  sound : ∀ q, result = some q → Plan p prev xs q.commands ∧ q.price = cost p q.commands
  cover : ∀ rs, Plan p prev xs rs → ∃ q, result = some q ∧ q.price ≤ cost p rs

abbrev Table := Array (Option Quote)

def Table.get (a : Table) (i : Nat) := a[i]?.join

def Table.Valid (a : Table) (p : Prices) (w n : Nat) :=
  a.size = n+1 ∧ ∀ k, k ≤ n → Best p (some w) (List.replicate k w) (Table.get a k)

def attempt (p : Prices) (row : Table) (n : Nat) (r : Run) :=
  (Table.get row (n-r.count)).map (fun x => x.cons p r)

def candidates (p : Prices) (prev : Option Nat) (w n : Nat) (row : Table) :=
  (available p prev w n).filterMap (attempt p row n)

def rowMin (p : Prices) (prev : Option Nat) (w n : Nat) (row : Table) :=
  (candidates p prev w n row).minOn? Quote.price

variable {p : Prices} {prev : Option Nat} {w n : Nat} {q : Quote} {row : Table}
  {r : Run} {rs : List Run}

theorem empty_best : Best p prev [] (some zero) := by
  constructor
  · rintro _ h;cases h;exact ⟨.empty _,rfl⟩
  · intro rs empty
    exact ⟨zero,rfl,Nat.zero_le _⟩

theorem take_first (ok : Plan p prev (List.replicate (n+1) w) rs) :
    ∃ r tail, rs = r::tail ∧ r ∈ available p prev w (n+1) ∧
      Plan p (some w) (List.replicate (n+1-r.count) w) tail := by
  rw [List.replicate_succ] at ok
  obtain ⟨r,ys,rest,rfl,legal,eq,suffix,plan⟩ := ok.start
  have size := congrArg List.length suffix
  rw [List.length_replicate,List.length_append,List.length_replicate] at size
  have pos := r.positive
  have value : ys = List.replicate (n+1-r.count) w := by
    apply List.append_cancel_left (as := List.replicate (r.count-1) w)
    rw [← suffix,List.replicate_append_replicate,show r.count-1+(n+1-r.count) = n by omega]
  rw [value] at plan
  exact ⟨_,_,rfl,available_iff.mpr ⟨legal,eq,by omega⟩,plan⟩

theorem build_one {k : Nat} (valid : r ∈ available p prev w k)
    (later : Plan p (some w) (List.replicate (k-r.count) w) rs) :
    Plan p prev (List.replicate k w) (r::rs) := by
  obtain ⟨ok,eq,fit⟩ := available_iff.mp valid
  have first := Plan.step ok (xs := List.replicate (k-r.count) w) (rs := rs)
    (by rw [eq];exact later)
  rwa [eq,List.replicate_append_replicate,Nat.add_sub_of_le fit] at first

theorem candidate_sound (ok : Table.Valid row p w n)
    (mem : q ∈ candidates p prev w (n+1) row) :
    Plan p prev (List.replicate (n+1) w) q.commands ∧ q.price = cost p q.commands := by
  obtain ⟨r,hr,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨v,got,rfl⟩ := Option.map_eq_some_iff.mp hit
  have pos := r.positive
  obtain ⟨plan,price⟩ := (ok.2 _ (by omega : n+1-r.count ≤ n)).sound _ got
  exact ⟨build_one hr plan,by rw [Quote.cons];simp [price]⟩

theorem candidate_covers (ok : Table.Valid row p w n)
    (valid : Plan p prev (List.replicate (n+1) w) rs) :
    ∃ v ∈ candidates p prev w (n+1) row, v.price ≤ cost p rs := by
  obtain ⟨r,tail,rfl,head,rest⟩ := take_first valid
  have pos := r.positive
  obtain ⟨x,got,le⟩ := (ok.2 _ (by omega : n+1-r.count ≤ n)).cover tail rest
  refine ⟨x.cons p r,List.mem_filterMap.mpr ⟨r,head,by simp [attempt,got]⟩,?_⟩
  exact Nat.add_le_add_left le _

theorem row_best (ok : Table.Valid row p w n) (prev : Option Nat) :
    Best p prev (List.replicate (n+1) w) (rowMin p prev w (n+1) row) := by
  constructor
  · intro q got
    exact candidate_sound ok (List.minOn?_mem got)
  · intro rs plan
    obtain ⟨v,mem,le⟩ := candidate_covers ok plan
    exact ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem mem),
      Nat.le_trans (List.apply_minOn_le_of_mem mem) le⟩

def suffixes (p : Prices) (w : Nat) : Nat → Table
  | 0 => #[some zero]
  | n+1 =>
    let row := suffixes p w n
    row.push (rowMin p (some w) w (n+1) row)

theorem suffixes_ok (p : Prices) (w n : Nat) : Table.Valid (suffixes p w n) p w n := by
  induction n with
  | zero =>
    refine ⟨rfl,?_⟩
    intro k le
    rw [show k = 0 by omega];exact empty_best
  | succ n ih =>
    rw [suffixes]
    refine ⟨by simp [ih.1],?_⟩
    intro j le
    by_cases same : j = n+1
    · subst j
      rw [Table.get,Array.getElem?_push,ite_eq_left ih.1.symm]
      exact row_best ih (some w)
    · have eq : Table.get ((suffixes p w n).push (rowMin p (some w) w (n+1)
          (suffixes p w n))) j = Table.get (suffixes p w n) j := by
        simp [Table.get,Array.getElem?_push,ih.1,same]
      rw [eq]
      exact ih.2 _ (by omega)

def piece (p : Prices) (prev : Option Nat) (w : Nat) : Nat → Option Quote
  | 0 => some zero
  | n+1 => rowMin p prev w (n+1) (suffixes p w n)

theorem piece_best (p : Prices) (prev : Option Nat) (w n : Nat) :
    Best p prev (List.replicate n w) (piece p prev w n) := by
  cases n with
  | zero => exact empty_best
  | succ n => exact row_best (suffixes_ok p w n) prev

end RCompress.Deflate.Describe
