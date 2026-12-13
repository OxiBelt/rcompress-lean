import RCompress.Algorithms.ZstdOffers

namespace RCompress.Zstd.BitPath
open LZ RCompress.Zstd.Quotient

abbrev Ranges := Array (List Span)
abbrev Rows := Nat → List Entry

def cache (g : Graph) : Ranges :=
  Array.ofFn fun i : Fin g.input.size => g.spans i.val

def spansAt (bank : Ranges) (i : Nat) := bank[i]?.getD []

def Known (g : Graph) (bank : Ranges) := ∀ i < g.input.size, spansAt bank i = g.thin i

theorem cached (g : Graph) (ok : g.Ordered) : Known g (cache g) := by
  intro i live
  simp [spansAt,cache,live,Graph.spans_eq ok]

def offers (g : Graph) (rows : Rows) (i p : Nat) : Token → List Entry
  | .lit _ => []
  | .copy d n => atMatch g rows i p d n

def copies (g : Graph) (bank : Ranges) (rows : Rows) (i p : Nat) :=
  ((spansAt bank i).flatMap Span.tokens).flatMap (offers g rows i p)

def extend (g : Graph) (i : Nat) (x : Entry) := { x with head := g.seed i :: x.head }

def solve (g : Graph) (bank : Ranges) (rows : Rows) (i p : Nat) : Nat → List Entry
  | 0 => if i < g.input.size then Frontier.prune Entry.label (copies g bank rows i p) else []
  | k+1 =>
    if i < g.input.size then
      let further := solve g bank rows (i+1) (p+1) k
      Frontier.prune Entry.label (copies g bank rows i p ++ further.map (extend g i))
    else []

variable {g : Graph} {bank : Ranges} {rows : Rows} {limit i p d n : Nat}
  {ts : List Token} {x : Entry} {xs : List Entry}

theorem copies_sound (ready : Live g) (stored : Known g bank) (here : i < g.input.size)
    (lo : p ≤ i) (hi : p ≤ limit) (hist : History g limit (i+1) rows)
    (mem : x ∈ copies g bank rows i p) : Valid g limit i p x := by
  rw [copies,stored i here] at mem
  obtain ⟨t,possible,choice⟩ := List.mem_flatMap.mp mem
  obtain ⟨s,within,contains⟩ := List.mem_flatMap.mp possible
  cases t with
  | lit => contradiction
  | copy d n =>
    obtain ⟨rfl,loLen,hiLen⟩ := Span.mem.mp contains
    exact atMatch_sound ready lo hi hist (Graph.thin_valid within loLen hiLen) choice

theorem copies_cover (ready : Live g) (stored : Known g bank) (here : i < g.input.size)
    (lo : p ≤ i) (hist : History g limit (i+1) rows)
    (path : Target g limit i p (.copy d n :: ts)) :
    ∃ x ∈ copies g bank rows i p, x.label.le (key p (.copy d n :: ts)) := by
  obtain ⟨s,mem,near,left,right⟩ := Graph.thin_cover ready.order path.1.1
  obtain ⟨x,member,le⟩ :=
    atMatch_cover ready lo hist (Graph.thin_valid mem left right) near path
  refine ⟨x,?_,le⟩
  rw [copies,stored i here]
  exact List.mem_flatMap.mpr ⟨.copy s.distance n,List.mem_flatMap.mpr
    ⟨s,mem,Span.mem.mpr ⟨rfl,left,right⟩⟩,member⟩

theorem literal_ok (here : i < g.input.size) (valid : Valid g limit (i+1) (p+1) x) :
    Valid g limit i p (extend g i x) := by
  refine ⟨⟨⟨Graph.seed_ok here,valid.path.1⟩,valid.path.2.1,valid.path.2.2⟩,?_,valid.state⟩
  change x.label = key p (.lit _ :: x.tokens g)
  rw [key_literal,valid.exact]

theorem target_live (path : Target g limit i p ts) : i < g.input.size := by
  cases ts with
  | nil => exact False.elim (path.2.2 rfl)
  | cons t ts =>
    have := path.1.1.1.move
    omega

theorem empty_row (g : Graph) (limit p : Nat) (over : ¬ i < g.input.size) :
    Row g limit i p [] := by
  refine ⟨by simp,?_⟩
  intro ts path
  exact False.elim (over (target_live path))

theorem used_bound (ad : Admits limit p ts) (used : Used p ts) : p ≤ limit := by
  induction ts generalizing p with
  | nil => exact False.elim (used rfl)
  | cons t ts ih =>
    cases t with
    | lit => exact Nat.le_of_succ_le (ih (p := p+1) ad used)
    | copy => exact (admit_match.mp ad).1

theorem first (ready : Live g) (stored : Known g bank) (here : i < g.input.size)
    (lo : p ≤ i) (hist : History g p (i+1) rows) :
    Row g p i p (copies g bank rows i p) := by
  refine ⟨fun _ => copies_sound ready stored here lo (Nat.le_refl _) hist,?_⟩
  intro ts path
  cases ts with
  | nil => exact False.elim (path.2.2 rfl)
  | cons t ts =>
    cases t with
    | copy => exact copies_cover ready stored here lo hist path
    | lit =>
      have nonempty : Group.groups (p+1) ts ≠ [] := path.2.2
      have allowed : Admits p (p+1) ts := path.2.1
      have := used_bound allowed nonempty
      omega

theorem next (ready : Live g) (stored : Known g bank) (here : i < g.input.size)
    (lo : p ≤ i) (hi : p ≤ limit) (hist : History g limit (i+1) rows)
    (more : Row g limit (i+1) (p+1) xs) :
    Row g limit i p (copies g bank rows i p ++ xs.map (extend g i)) := by
  constructor
  · intro x mem
    rcases List.mem_append.mp mem with head | rest
    · exact copies_sound ready stored here lo hi hist head
    · obtain ⟨v,prior,rfl⟩ := List.mem_map.mp rest
      exact literal_ok here (more.sound v prior)
  · intro ts path
    cases ts with
    | nil => exact False.elim (path.2.2 rfl)
    | cons t ts =>
      cases t with
      | copy =>
        obtain ⟨y,mem,low⟩ := copies_cover ready stored here lo hist path
        exact ⟨y,List.mem_append.mpr (.inl mem),low⟩
      | lit b =>
        have tail : Target g limit (i+1) (p+1) ts := ⟨path.1.2,path.2⟩
        obtain ⟨y,mem,low⟩ := more.covers ts tail
        rw [key_literal]
        exact ⟨_,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y,mem,rfl⟩)),low⟩

theorem solve_ok (ready : Live g) (stored : Known g bank) (lo : p ≤ i)
    (hist : History g limit (i+1) rows) (fuel : Nat) (cut : p+fuel = limit) :
    let result := solve g bank rows i p fuel
    Row g limit i p result ∧ result.length ≤ 3 := by
  induction fuel generalizing i p with
  | zero =>
    have eq : limit = p := cut.symm
    subst limit
    rw [solve]
    split
    next here =>
      have ok := first ready stored here lo hist
      exact ⟨ok.prune,ok.short⟩
    next done => exact ⟨empty_row _ _ _ done,by simp⟩
  | succ fuel ih =>
    rw [solve]
    split
    next here =>
      have tail := (ih (Nat.succ_le_succ lo) (fun j le => hist j (by omega)) (by omega)).1
      have ok := next ready stored here lo (by omega) hist tail
      exact ⟨ok.prune,ok.short⟩
    next done => exact ⟨empty_row _ _ _ done,by simp⟩

end RCompress.Zstd.BitPath
