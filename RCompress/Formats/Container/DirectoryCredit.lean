import RCompress.Formats.Container.DirectoryDebt

namespace RCompress.Container.Stream.Debt

theorem extend (pre xs : List Located) :
    xs.foldl step (summary pre) = summary (pre++xs) :=
  online _ _ snoc pre xs

theorem absorbing (xs : List Located) : xs.foldl step mismatch = mismatch := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have dead : step mismatch a = mismatch := by
      rw [step]
      cases a.entry with
      | some => rfl
      | none => cases a.directory <;> rfl
    rw [List.foldl_cons,dead,ih]

theorem strip (pre xs : List Located) {i r : Nat} {rows : List Entry}
    (hit : summary pre = due i r rows) :
    summary (pre++xs) =
      if (xs.filterMap Located.directory).isEmpty then
        reconcile i r (removeFront (xs.filterMap Located.entry) rows)
      else mismatch := by
  obtain ⟨d,ds,rep,eq⟩ := due_iff.mp hit
  rw [summary,List.filterMap_append,List.filterMap_append,ds]
  cases xs.filterMap Located.directory with
  | nil =>
    rw [List.append_nil,compareAll,rep,removeFront_append,
      removeFront_iff.mpr eq]
    rfl
  | cons => rfl

end RCompress.Container.Stream.Debt

namespace RCompress.Container.Stream.Debt

variable {pre xs : List Located} {p : Nat}

theorem irreversible (bad : summary pre = mismatch) (xs : List Located) :
    ¬ DirectoryAt (pre++xs) p := by
  rw [← exact,fold,← extend,bad,absorbing]
  intro hit
  contradiction

theorem future {i r : Nat} {rows : List Entry} (hit : summary pre = due i r rows) :
    DirectoryAt (pre++xs) p ↔ p = i ∧ xs.filterMap Located.directory = [] ∧
      xs.filterMap Located.entry = rows ∧
      r = ((pre++xs).findSome? Located.echo).getD 0 := by
  rw [← exact,fold,strip _ _ hit]
  cases xs.filterMap Located.directory with
  | cons => simp [check]
  | nil =>
    simp only [List.isEmpty_nil,↓reduceIte,true_and]
    cases h : removeFront (xs.filterMap Located.entry) rows with
    | none =>
      have ne : xs.filterMap Located.entry ≠ rows := by
        intro eq
        have v := (removeFront_iff (a := xs.filterMap Located.entry) (b := rows)
          (r := [])).mpr (by simpa using eq.symm)
        rw [v] at h;contradiction
      simp [ne,reconcile,check]
    | some tail =>
      have eq := removeFront_iff.mp h
      cases tail with
      | nil =>
        rw [List.append_nil] at eq
        simp [reconcile,check,eq,eq_comm,and_comm]
      | cons x more =>
        have ne : xs.filterMap Located.entry ≠ rows := by
          have len := congrArg List.length eq
          rw [List.length_append,List.length_cons] at len
          intro same
          have := congrArg List.length same
          omega
        simp [ne,reconcile,check]

end RCompress.Container.Stream.Debt

namespace RCompress.Container.Stream.Debt
namespace Budget

abbrev Weight := Entry → Nat

def weight (w : Weight) (xs : List Entry) := (xs.map w).sum

/-- Unit weights count row comparisons. Header lengths charge
    the maximum possible number of compared byte pairs per row. -/
def pairs (w : Weight) : List Entry → List Entry → Nat
  | [], _ | _, [] => 0
  | x::xs,y::ys => min (w x) (w y) + if x = y then pairs w xs ys else 0

theorem before (w : Weight) (xs ys : List Entry) :
    pairs w xs ys ≤ weight w xs ∧ pairs w xs ys ≤ weight w ys := by
  induction xs generalizing ys with
  | nil => simp [pairs,weight]
  | cons x xs ih =>
    cases ys with
    | nil => simp [pairs,weight]
    | cons y ys =>
      have h := ih ys
      rw [pairs]
      simp only [weight,List.map_cons,List.sum_cons] at h ⊢
      split <;> omega

theorem matched (w : Weight) {xs ys tail : List Entry} (ok : removeFront xs ys = some tail) :
    pairs w xs ys = weight w xs ∧ pairs w xs ys + weight w tail = weight w ys := by
  obtain rfl := removeFront_iff.mp ok
  clear ok
  have exact : pairs w xs (xs++tail) = weight w xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [pairs,ih,weight]
  exact ⟨exact,by rw [exact];simp [weight]⟩

def past (w : Weight) : Debt → Nat
  | prior rev => weight w rev
  | _ => 0

def left (w : Weight) : Debt → Nat
  | due _ _ rows => weight w rows
  | _ => 0

def content (w : Weight) (a : Located) := (a.entry.map w).getD 0

def offered (w : Weight) (a : Located) :=
  match a.directory with
  | some (_,d) => weight w d.entries
  | none => 0

def cost (w : Weight) (q : Debt) (a : Located) :=
  match q,a.entry,a.directory with
  | prior rev,none,some (_,d) => pairs w rev.reverse d.entries
  | due _ _ rows,some e,_ => pairs w [e] rows
  | _,_,_ => 0

def work (w : Weight) : Debt → List Located → Nat
  | _, [] => 0
  | q, a::as => cost w q a + work w (step q a) as

def Conserves (q : Debt) (x limit : Nat) := x ≤ limit ∧ (q ≠ mismatch → x = limit)

theorem accounting (w : Weight) (xs ys : List Entry) (p r : Nat) :
    let q := reconcile p r (removeFront xs ys)
    Conserves q (pairs w xs ys + past w q) (weight w xs) ∧
    Conserves q (pairs w xs ys + left w q) (weight w ys) := by
  dsimp only
  cases h : removeFront xs ys with
  | none =>
    simpa [Conserves,reconcile,past,left] using before w xs ys
  | some tail =>
    obtain ⟨a,b⟩ := matched w h
    simp only [Conserves,reconcile,past,left]
    omega

end Budget
end RCompress.Container.Stream.Debt

namespace RCompress.Container.Stream.Debt.Budget

theorem local_step (w : Weight) (q : Debt) (a : Located) :
    Conserves (step q a) (cost w q a + past w (step q a)) (past w q + content w a) ∧
    Conserves (step q a) (cost w q a + left w (step q a)) (left w q + offered w a) := by
  cases h : a.entry with
  | some e =>
    have no := separate h
    cases q with
    | prior rev =>
      simp [Conserves,step,cost,h,no,observe,past,left,content,offered,weight,Nat.add_comm]
    | due p r rows =>
      simpa [step,cost,h,no,observe,past,left,content,offered,weight] using
        accounting w [e] rows p r
    | mismatch => simp [step,cost,h,no,observe,past,left,content,offered,Conserves]
  | none =>
    cases d : a.directory with
    | none => cases q <;> simp [step,cost,h,d,content,offered,Conserves]
    | some pair =>
      obtain ⟨i,dir⟩ := pair
      cases q with
      | prior rev =>
        simpa [step,cost,h,d,announce,past,left,content,offered,weight] using
          accounting w rev.reverse dir.entries i dir.repeated
      | due p r rows => simp [step,cost,h,d,announce,past,left,content,offered,Conserves]
      | mismatch => simp [step,cost,h,d,announce,past,left,content,offered,Conserves]

end RCompress.Container.Stream.Debt.Budget

namespace RCompress.Container.Stream.Debt.Budget

theorem chain {bank : Debt → Nat} {gain : Located → Nat}
    {w : Weight}
    (one : ∀ q a, Conserves (step q a) (cost w q a + bank (step q a)) (bank q + gain a))
    (xs : List Located) (q : Debt) :
    Conserves (xs.foldl step q) (work w q xs + bank (xs.foldl step q))
      (bank q + (xs.map gain).sum) := by
  induction xs generalizing q with
  | nil => simp [Conserves,work]
  | cons x xs ih =>
    have a := one q x
    have b := ih (step q x)
    rw [List.foldl_cons,work,List.map_cons,List.sum_cons]
    constructor
    · have := a.1
      have := b.1
      omega
    · intro alive
      have p := b.2 alive
      have r := a.2 (fun dead => alive (by rw [dead,absorbing]))
      omega

theorem from_start (w : Weight) (xs : List Located) :
    let used := work w start xs
    let q := summary xs
    Conserves q (used + past w q) (xs.map (content w)).sum ∧
    Conserves q (used + left w q) (xs.map (offered w)).sum := by
  dsimp only
  rw [← fold]
  constructor
  · simpa only [show past w start = 0 from rfl,Nat.zero_add] using
      chain (bank := past w) (gain := content w) (w := w)
        (fun q a => (local_step w q a).1) xs start
  · simpa only [show left w start = 0 from rfl,Nat.zero_add] using
      chain (bank := left w) (gain := offered w) (w := w)
        (fun q a => (local_step w q a).2) xs start

end RCompress.Container.Stream.Debt.Budget

namespace RCompress.Container.Stream.Debt.Budget

theorem maximum (w : Weight) (cs : List Located) :
    work w start cs ≤ min (cs.map (content w)).sum (cs.map (offered w)).sum := by
  obtain ⟨a,b⟩ := from_start w cs
  have := a.1
  have := b.1
  omega

theorem retained (w : Weight) (cs : List Located) :
    let q := summary cs
    past w q + left w q ≤ max (cs.map (content w)).sum (cs.map (offered w)).sum := by
  obtain ⟨a,b⟩ := from_start w cs
  have := a.1
  have := b.1
  have excl : past w (summary cs) = 0 ∨ left w (summary cs) = 0 := by
    cases summary cs <;> simp [past,left]
  dsimp only
  omega

theorem saturated (w : Weight) {cs : List Located} {pos : Nat} {d : Directory}
    (dir : cs.filterMap Located.directory = [(pos,d)])
    (ok : d.entries = cs.filterMap Located.entry) :
    work w start cs = (cs.map (content w)).sum ∧
    work w start cs = (cs.map (offered w)).sum := by
  have eq : summary cs = due pos d.repeated [] :=
    due_iff.mpr ⟨d,dir,rfl,by simpa⟩
  obtain ⟨a,b⟩ := from_start w cs
  rw [eq] at a b
  simpa [past,left,weight] using And.intro (a.2 (by simp)) (b.2 (by simp))

end RCompress.Container.Stream.Debt.Budget

namespace RCompress.Container.Stream.Debt.Budget

def resident (w : Weight) (q : Debt) := past w q + left w q

def peak (w : Weight) (q : Debt) : List Located → Nat
  | [] => resident w q
  | a::xs => max (resident w q) (peak w (step q a) xs)

def after : Debt → Bool
  | prior _ => false
  | _ => true

theorem stays (w : Weight) (q : Debt) (x : Located) (seen : after q) :
    after (step q x) ∧ resident w (step q x) ≤ resident w q := by
  cases q with
  | prior => contradiction
  | mismatch =>
    have hit : step mismatch x = mismatch := absorbing [x]
    rw [hit]
    exact ⟨rfl,Nat.le_refl _⟩
  | due p r rows =>
    cases h : x.entry with
    | none =>
      rw [step,h]
      cases e : x.directory with
      | none => exact ⟨rfl,Nat.le_refl _⟩
      | some pair => exact ⟨rfl,Nat.zero_le _⟩
    | some a =>
      rw [step,h]
      change after (observe (due p r rows) a) ∧ resident w (observe (due p r rows) a) ≤ _
      rw [observe]
      cases e : removeFront [a] rows with
      | none => exact ⟨rfl,Nat.zero_le _⟩
      | some rest =>
        obtain rfl := removeFront_iff.mp e
        exact ⟨rfl,by simp [resident,past,left,reconcile,weight]⟩

theorem downstream (w : Weight) (xs : List Located) (q : Debt) (seen : after q) :
    peak w q xs = resident w q := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    have h := stays w q x seen
    rw [peak,ih _ h.1,Nat.max_eq_left h.2]

theorem initial (w : Weight) (rev : List Entry) (xs : List Located)
    (early : xs.filterMap Located.directory = []) (tail : List Located) :
    peak w (prior rev) (xs++tail) = peak w (xs.foldl step (prior rev)) tail := by
  induction xs generalizing rev with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons] at early
    cases h : x.directory with
    | some p => rw [h] at early;contradiction
    | none =>
      rw [h] at early
      have next : ∃ z, step (prior rev) x = prior z ∧
          resident w (prior rev) ≤ resident w (prior z) := by
        rw [step,h]
        cases x.entry with
        | none => exact ⟨rev,rfl,Nat.le_refl _⟩
        | some a => exact ⟨a::rev,rfl,by simp [resident,past,left,weight]⟩
      obtain ⟨v,eq,le⟩ := next
      rw [List.cons_append,peak,List.foldl_cons,eq,← ih v early]
      apply Nat.max_eq_right
      cases xs++tail <;> rw [peak] <;> omega

end RCompress.Container.Stream.Debt.Budget

namespace RCompress.Container.Stream.Debt.Budget

/-- For a matching directory at this position, the largest retained
    queue occurs immediately before or immediately after it. -/
theorem peak_at (w : Weight) (earlier later : List Located)
    (x : Located) (i : Nat) (d : Directory)
    (priorOnly : earlier.filterMap Located.directory = [])
    (dir : x.directory = some (i,d))
    (aligned : d.entries = earlier.filterMap Located.entry ++ later.filterMap Located.entry) :
    peak w start (earlier++x::later) =
      max (weight w (earlier.filterMap Located.entry)) (weight w (later.filterMap Located.entry)) := by
  have empty : x.entry = none := by
    cases h : x.entry with
    | none => rfl
    | some e => rw [separate h] at dir;contradiction
  have eq : earlier.foldl step start = prior (earlier.filterMap Located.entry).reverse :=
    (fold earlier).trans (prior_iff.mpr ⟨priorOnly,rfl⟩)
  have advance : step (prior (earlier.filterMap Located.entry).reverse) x =
      due i d.repeated (later.filterMap Located.entry) := by
    rw [step,empty,dir]
    simp only [announce,List.reverse_reverse,removeFront_iff.mpr aligned]
    rfl
  rw [show peak w start (earlier++x::later) =
      peak w (earlier.foldl step start) (x::later) from initial w [] earlier priorOnly _,
    eq,peak,advance,downstream _ _ _ rfl]
  simp [resident,past,left,weight]

theorem optimum (a b : Nat) : (a+b+1)/2 ≤ max a b ∧
    ((a+b+1)/2 = max a b ↔ (a ≤ b+1 ∧ b ≤ a+1)) := by omega

end RCompress.Container.Stream.Debt.Budget

namespace RCompress.Container.Stream.Debt.Queue
open Budget

def rows : Weight := fun _ => 1
def bytes : Weight := fun e => e.head.length

def probe (w : Weight) (xs : List Located) : Nat × Nat × Nat := Id.run do
  let mut q := start
  let mut touched := 0
  let mut largest := 0
  let mut index := 0
  let mut first := 0
  for a in xs do
    index := index+1
    touched := touched+cost w q a
    q := step q a
    largest := max largest (past w q + left w q)
    if q == mismatch && first == 0 then first := index
  return (touched,largest,first)

def check (w : Weight) (xs : List Located) : Bool :=
  let (touched,largest,first) := probe w xs
  let actual := (xs.map (content w)).sum
  let advertised := (xs.map (offered w)).sum
  let q := summary xs
  touched == work w start xs && largest == peak w start xs && touched ≤ min actual advertised &&
    largest ≤ max actual advertised && ((first != 0) == (q == mismatch)) &&
    (q == mismatch || (touched+past w q == actual && touched+left w q == advertised))

end RCompress.Container.Stream.Debt.Queue
