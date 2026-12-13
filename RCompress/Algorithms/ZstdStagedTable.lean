import RCompress.Algorithms.ZstdStagedRow

namespace RCompress.Zstd.BitPath.Stage
open LZ RCompress.Zstd.Quotient

abbrev Book := Array Staged

def Ready (g : Graph) (limit start : Nat) (book : Book) :=
  ∀ i, start ≤ i → i < g.input.size → Serves g limit i (book[i]?.getD default)

def expand (g : Graph) (book : Book) (i p : Nat) : Nat → List Entry
  | 0 =>
    if i < g.input.size then Frontier.prune Entry.label ((book[i]?.getD default).release p)
    else []
  | n+1 =>
    if i < g.input.size then
      let now := (book[i]?.getD default).release p
      let more := expand g book (i+1) (p+1) n
      Frontier.prune Entry.label (now ++ more.map (extend g i))
    else []

variable {g : Graph} {limit start i p n : Nat} {book : Book}

theorem expanded (ok : Ready g limit i book) (lo : p ≤ i) (supply : p + n = limit) :
    let seen := expand g book i p n
    Row g limit i p seen ∧ seen.length ≤ 3 := by
  induction n generalizing i p with
  | zero =>
    rw [expand]
    split
    next here =>
      obtain ⟨sound,matched⟩ := (ok i (Nat.le_refl _) here).2 p lo (by omega)
      have row : Row g limit i p ((book[i]?.getD default).release p) := by
        refine ⟨sound,?_⟩
        intro ts path
        cases ts with
        | nil => exact False.elim (path.2.2 rfl)
        | cons t ts =>
          cases t with
          | copy d n => exact matched d n ts path
          | lit =>
            have bound := used_bound (p := p+1) (ts := ts) (limit := limit) path.2.1 path.2.2
            omega
      exact ⟨row.prune,row.short⟩
    next done => exact ⟨empty_row _ _ _ done,by simp⟩
  | succ n ih =>
    rw [expand]
    split
    next here =>
      obtain ⟨sound,matched⟩ := (ok i (Nat.le_refl _) here).2 p lo (by omega)
      have later := (ih (i := i+1) (p := p+1) (fun j le => ok j (by omega)) (by omega)
        (by omega)).1
      have row : Row g limit i p (((book[i]?.getD default).release p) ++
          (expand g book (i+1) (p+1) n).map (extend g i)) := by
        constructor
        · intro x mem
          rcases List.mem_append.mp mem with hit | tail
          · exact sound _ hit
          obtain ⟨u,hu,rfl⟩ := List.mem_map.mp tail
          exact literal_ok here (later.sound u hu)
        · intro ts path
          cases ts with
          | nil => exact False.elim (path.2.2 rfl)
          | cons t ts =>
            cases t with
            | copy d k =>
              obtain ⟨x,h,le⟩ := matched d k ts path
              exact ⟨x,List.mem_append.mpr (.inl h),le⟩
            | lit b =>
              obtain ⟨y,mem,le⟩ := later.covers ts ⟨path.1.2,path.2⟩
              rw [key_literal]
              exact ⟨_,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y,mem,rfl⟩)),le⟩
      exact ⟨row.prune,row.short⟩
    next done => exact ⟨empty_row _ _ _ done,by simp⟩

end RCompress.Zstd.BitPath.Stage

namespace RCompress.Zstd.BitPath.Stage
open LZ RCompress.Zstd.Quotient

structure Tables where
  rows : BitPath.Table
  book : Book

def begin (g : Graph) : Tables :=
  ⟨Array.replicate (g.input.size+1) [],Array.replicate g.input.size default⟩

def write (g : Graph) (bank : Ranges) (limit : Nat) (t : Tables) (i : Nat) :=
  let best := stage g bank (view t.rows) i
  let book := t.book.setIfInBounds i best
  let row := expand g book i 0 limit
  Tables.mk (t.rows.setIfInBounds i row) book

def descend (g : Graph) (bank : Ranges) (limit : Nat) (t : Tables) : Nat → Tables
  | 0 => t
  | n+1 => descend g bank limit (write g bank limit t n) n

def compute (g : Graph) (limit : Nat) :=
  descend g (cache g) limit (begin g) g.input.size

structure Certified (g : Graph) (limit i : Nat) (t : Tables) : Prop where
  length : t.book.size = g.input.size
  summary : Ready g limit i t.book
  complete : Built g limit i t.rows

variable {g : Graph} {bank : Ranges} {limit i : Nat} {t : Tables}

theorem initial (g : Graph) (limit : Nat) : Certified g limit g.input.size (begin g) := by
  refine ⟨by simp [begin],by intro j lo hi;omega,by simp [begin],?_,?_⟩
  · intro j lo hi
    simp [view,begin,show j < g.input.size+1 by omega]
    exact empty_row _ _ _ (by omega)
  · intro j lo hi
    simp [view,begin,show j < g.input.size+1 by omega]

theorem written (ready : Live g) (cached : Known g bank)
    (live : i < g.input.size) (valid : Certified g limit (i+1) t) :
    Certified g limit i (write g bank limit t i) := by
  obtain ⟨size,history,rowsize,prior,bound⟩ := valid
  let book := t.book.setIfInBounds i (stage g bank (view t.rows) i)
  have now : Ready g limit i book := by
    intro j low high
    by_cases same : i = j
    · subst j
      simp [book,show i < t.book.size by omega]
      exact serves ready cached live prior
    · simp [book,same]
      exact history j (by omega) high
  obtain ⟨ok,width⟩ := expanded (p := 0) (n := limit) now (Nat.zero_le _) (Nat.zero_add _)
  have added (j : Nat) (low : i ≤ j) (high : j ≤ g.input.size) :
      let v := view (write g bank limit t i).rows j
      Row g limit j 0 v ∧ v.length ≤ 3 := by
    by_cases same : i = j
    · subst j
      simp only [view,write,Array.getElem?_setIfInBounds_self,ite_eq_left (by omega : i < t.rows.size),
        Option.getD_some]
      exact ⟨ok,width⟩
    · have eq : view (write g bank limit t i).rows j = view t.rows j := by simp [view,write,same]
      rw [eq]
      exact ⟨prior j (by omega) high,bound j (by omega) high⟩
  exact ⟨by simp [write,size],now,by simp [write,rowsize],
    fun j lo hi => (added j lo hi).1,fun j lo hi => (added j lo hi).2⟩

theorem descending (ready : Live g) (stored : Known g bank)
    (hi : i ≤ g.input.size) (prior : Certified g limit i t) :
    Certified g limit 0 (descend g bank limit t i) := by
  induction i generalizing t with
  | zero => exact prior
  | succ i ih => rw [descend];exact ih (by omega) (written ready stored hi prior)

theorem computed (ready : Live g) (limit : Nat) : Certified g limit 0 (compute g limit) :=
  descending ready (cached g ready.order) (Nat.le_refl _) (initial g limit)

end RCompress.Zstd.BitPath.Stage

namespace RCompress.Zstd.BitPath.Stage
open LZ RCompress.Zstd.Quotient

def result (g : Graph) (limit : Nat) :=
  let entries := view (compute g limit).rows 0
  let winner := (BitPath.start g 0 :: entries).minOn (fun x => x.label.bits) (by simp)
  winner.tokens g

theorem solved {g : Graph} (h : Live g) (limit : Nat) :
    let ts := result g limit
    g.Route 0 ts ∧ Admits limit 0 ts ∧
      ∀ other, g.Route 0 other → Admits limit 0 other → score ts ≤ score other := by
  let table := (compute g limit).rows
  have row := (computed h limit).complete.2.1 0 (Nat.zero_le _) (Nat.zero_le _)
  let options := BitPath.start g 0 :: view table 0
  let x := options.minOn (fun x => x.label.bits) (by simp [options])
  have valid : g.Route 0 (x.tokens g) ∧ Admits limit 0 (x.tokens g) ∧
      x.label.bits = score (x.tokens g) := by
    have selected : x ∈ options := List.minOn_mem
    rcases List.mem_cons.mp selected with eq | hit
    · rw [eq]
      exact ⟨ending_ok g 0,by simp [BitPath.start,Entry.tokens,ending,Admits,no_matches],
        by simp [BitPath.start,Entry.tokens,score,ending,key_terminal]⟩
    · have good := row.sound x hit
      exact ⟨good.path.1,good.path.2.1,congrArg Label.bits good.exact⟩
  refine ⟨valid.1,valid.2.1,?_⟩
  intro ts legal admitted
  have beat (v : Entry) (mem : v ∈ options) : x.label.bits ≤ v.label.bits :=
    List.apply_minOn_le_of_mem (f := fun z => z.label.bits) mem
  change score (x.tokens g) ≤ _
  rw [← valid.2.2]
  by_cases more : Used 0 ts
  · obtain ⟨v,hv,le⟩ := row.covers ts ⟨legal,admitted,more⟩
    exact Nat.le_trans (beat v (List.mem_cons_of_mem _ hv))
      (Nat.le_trans (Nat.le_add_right ..) le)
  · rw [no_copy legal more]
    simpa [score,BitPath.start,ending,key_terminal] using beat (BitPath.start g 0) List.mem_cons_self

theorem equal_score {g : Graph} (h : Live g) (limit : Nat) :
    score (result g limit) = score (BitPath.parse g limit 0) := by
  have exact := solved h limit
  have direct := parse_valid h (Nat.zero_le _) limit
  exact Nat.le_antisymm (exact.2.2 _ direct.1 direct.2)
    (optimal h (Nat.zero_le _) exact.1 exact.2.1)

end RCompress.Zstd.BitPath.Stage
