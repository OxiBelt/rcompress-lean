import RCompress.Algorithms.ZstdRows

namespace RCompress.Zstd.BitPath
open LZ RCompress.Zstd.Quotient

abbrev Table := Array (List Entry)
def view (table : Table) : Rows := fun i => table[i]?.getD []

def Built (g : Graph) (limit start : Nat) (table : Table) :=
  table.size = g.input.size+1 ∧ History g limit start (view table) ∧
    ∀ j, start ≤ j → j ≤ g.input.size → (view table j).length ≤ 3

def update (g : Graph) (bank : Ranges) (limit : Nat) (table : Table) (i : Nat) :=
  let row := solve g bank (view table) i 0 limit
  table.setIfInBounds i row

def fill (g : Graph) (bank : Ranges) (limit : Nat) (table : Table) : Nat → Table
  | 0 => table
  | i+1 => fill g bank limit (update g bank limit table i) i

def build (g : Graph) (limit : Nat) :=
  fill g (cache g) limit (Array.replicate (g.input.size+1) []) g.input.size

variable {g : Graph} {i limit : Nat} {table : Table} {bank : Ranges} {ts : List Token}

theorem updated (ready : Live g) (stored : Known g bank) (hi : i < g.input.size)
    (prior : Built g limit (i+1) table) : Built g limit i (update g bank limit table i) := by
  obtain ⟨size,hist,width⟩ := prior
  obtain ⟨ok,short⟩ := solve_ok ready stored (Nat.zero_le i) hist limit (Nat.zero_add _)
  have row (j : Nat) (low : i ≤ j) (high : j ≤ g.input.size) :
      let v := view (update g bank limit table i) j
      Row g limit j 0 v ∧ v.length ≤ 3 := by
    by_cases same : i = j
    · subst j
      simp only [view,update,Array.getElem?_setIfInBounds_self,ite_eq_left (by omega : i < table.size),
        Option.getD_some]
      exact ⟨ok,short⟩
    · have eq : view (update g bank limit table i) j = view table j := by
        simp [view,update,same]
      rw [eq]
      exact ⟨hist j (by omega) high,width j (by omega) high⟩
  exact ⟨by simp [update,size],fun j l h => (row j l h).1,fun j l h => (row j l h).2⟩

theorem filled (ready : Live g) (stored : Known g bank) (hi : i ≤ g.input.size)
    (prior : Built g limit i table) : Built g limit 0 (fill g bank limit table i) := by
  induction i generalizing table with
  | zero => exact prior
  | succ i ih => rw [fill];exact ih (by omega) (updated ready stored hi prior)

theorem built (ready : Live g) (limit : Nat) : Built g limit 0 (build g limit) := by
  apply filled ready (cached g ready.order) (Nat.le_refl _)
  refine ⟨by simp,?_,?_⟩
  · intro j low hi
    rw [show j = g.input.size by omega]
    simp only [view]
    simp
    exact empty_row _ _ _ (by omega)
  · intro j _ hi
    simp [view,show j < g.input.size+1 by omega]

theorem entry_count (ready : Live g) (limit : Nat) :
    ((build g limit).toList.map List.length).sum ≤ 3*(g.input.size+1) := by
  have ok := built ready limit
  have each : ∀ r ∈ (build g limit).toList, r.length ≤ 3 := by
    intro r mem
    obtain ⟨j,eq⟩ := List.mem_iff_getElem?.mp mem
    rw [Array.getElem?_toList] at eq
    have bounds := (Array.getElem?_eq_some_iff.mp eq).choose
    have bound := ok.2.2 j (Nat.zero_le _) (by rw [ok.1] at bounds;omega)
    simpa [view,eq] using bound
  have upper (rows : List (List Entry)) (h : ∀ r ∈ rows, r.length ≤ 3) :
      (rows.map List.length).sum ≤ 3*rows.length := by
    induction rows with
    | nil => simp
    | cons r rows ih =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
      have := ih tail
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  simpa [ok.1] using upper _ each

def start (g : Graph) (i : Nat) : Entry :=
  ⟨terminal (g.input.size-i),[],i⟩

def candidates (g : Graph) (limit i : Nat) := start g i :: view (build g limit) i

def choose (g : Graph) (limit i : Nat) :=
  (candidates g limit i).minOn (fun x => x.label.bits) (by simp [candidates])

def parse (g : Graph) (limit i : Nat) := (choose g limit i).tokens g

theorem candidate_valid (ready : Live g) (inside : i ≤ g.input.size) {x : Entry}
    (mem : x ∈ candidates g limit i) :
    g.Route i (x.tokens g) ∧ Admits limit 0 (x.tokens g) ∧ x.label.bits = score (x.tokens g) := by
  rcases List.mem_cons.mp mem with rfl | hit
  · exact ⟨ending_ok g i,by simp [start,Entry.tokens,ending,Admits,no_matches],
      by simp [start,Entry.tokens,score,ending,key_terminal]⟩
  · have ok := ((built ready limit).2.1 i (Nat.zero_le _) inside).sound x hit
    exact ⟨ok.path.1,ok.path.2.1,congrArg Label.bits ok.exact⟩

theorem parse_valid (ready : Live g) (inside : i ≤ g.input.size) (limit : Nat) :
    g.Route i (parse g limit i) ∧ Admits limit 0 (parse g limit i) := by
  have ok := candidate_valid (x := choose g limit i) (limit := limit) ready inside List.minOn_mem
  exact ⟨ok.1,ok.2.1⟩

theorem optimal (ready : Live g) (inside : i ≤ g.input.size)
    (path : g.Route i ts) (legal : Admits limit 0 ts) :
    score (parse g limit i) ≤ score ts := by
  have eq := (candidate_valid (x := choose g limit i) (limit := limit) ready inside List.minOn_mem).2.2
  rw [parse,← eq]
  have beat (x : Entry) (mem : x ∈ candidates g limit i) :
      (choose g limit i).label.bits ≤ x.label.bits :=
    List.apply_minOn_le_of_mem (f := fun x => x.label.bits) mem
  by_cases used : Used 0 ts
  · have row := (built ready limit).2.1 i (Nat.zero_le _) inside
    obtain ⟨x,h,le⟩ := row.covers ts ⟨path,legal,used⟩
    exact Nat.le_trans (beat x (List.mem_cons_of_mem _ h))
      (Nat.le_trans (Nat.le_add_right ..) le)
  · rw [no_copy path used]
    have best := beat (start g i) List.mem_cons_self
    simpa [score,start,ending,key_terminal] using best

end RCompress.Zstd.BitPath
