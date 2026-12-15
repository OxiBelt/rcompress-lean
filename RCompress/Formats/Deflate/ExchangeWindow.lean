import RCompress.Formats.Deflate.XWindowModel

namespace RCompress.Deflate.Describe.Transpose.Sweep

abbrev Entry := Nat × Int
abbrev Grid := Array (Array (Option Entry))

def empty : Grid := Array.replicate 16 #[]

def get (rows : Grid) (u v : Nat) : Option Entry :=
  (rows[u]?.getD #[])[v]?.getD none

def widthAt (ws : Array Nat) (i : Nat) := ws[i]?.getD 0

theorem width (xs : List Nat) (i : Nat) :
    widthAt xs.toArray i = PrefixCode.width xs i := by
  rw [widthAt,List.getElem?_toArray,PrefixCode.width]

theorem present {xs : List Nat} {i u : Nat} (hit : xs[i]? = some u) :
    widthAt xs.toArray i = u := by rw [width,PrefixCode.width,hit];rfl

theorem seen {xs : List Nat} {i : Nat} (pos : 0 < widthAt xs.toArray i) :
    xs[i]? = some (widthAt xs.toArray i) := by
  rw [width,PrefixCode.width] at pos ⊢
  cases hit : xs[i]? with
  | some => rfl
  | none => simp [hit] at pos

def winner (old : Option Entry) (next : Entry) :=
  match old with
  | none => some next
  | some prev => some (if next.2 < prev.2 then next else prev)

def Leads (m : Market) (a : Array Nat) (u v n : Nat) (e : Option Entry) :=
  (∀ i cost, e = some (i,cost) → i < n ∧ widthAt a i = u ∧ cost = m.directed i u v) ∧
  ∀ j, j < n → widthAt a j = u → ∃ i cost, e = some (i,cost) ∧ cost ≤ m.directed j u v

def Ready (m : Market) (a : Array Nat) (n : Nat) (rows : Grid) :=
  rows.size = 16 ∧ ∀ u v, u < 16 → v < 16 → Leads m a u v n (get rows u v)

theorem start (m : Market) (a : Array Nat) : Ready m a 0 empty := by
  refine ⟨by simp [empty],?_⟩
  intro u v _ _
  have miss : get empty u v = none := by
    rw [get,empty,Array.getElem?_replicate]
    split <;> simp
  simp [Leads,miss]

end RCompress.Deflate.Describe.Transpose.Sweep

namespace RCompress.Deflate.Describe.Transpose.Sweep

def enter (m : Market) (a : Array Nat) (rows : Grid) (i : Nat) : Grid :=
  let u := widthAt a i
  if h : u < rows.size then
    let next := (List.range 16).map fun v => winner (get rows u v) (i,m.directed i u v)
    rows.set u next.toArray
  else rows

theorem size (m : Market) (a : Array Nat) (rows : Grid) (i : Nat) :
    (enter m a rows i).size = rows.size := by
  unfold enter
  dsimp only
  split <;> simp

theorem read (m : Market) (a : Array Nat) {rows : Grid} (sz : rows.size = 16)
    (i u v : Nat) (lo : u < 16) (hi : v < 16) :
    get (enter m a rows i) u v =
      if widthAt a i = u then winner (get rows u v) (i,m.directed i u v)
      else get rows u v := by
  dsimp only [enter]
  by_cases same : widthAt a i = u
  · subst u
    rw [dite_eq_left (by omega),ite_eq_left rfl]
    unfold get
    rw [Array.getElem?_set]
    simp [List.getElem?_range hi]
  · rw [ite_eq_right same]
    split
    · unfold get
      rw [Array.getElem?_set]
      simp [same]
    · rfl

end RCompress.Deflate.Describe.Transpose.Sweep

namespace RCompress.Deflate.Describe.Transpose.Sweep

variable {m : Market} {a : Array Nat} {n : Nat} {rows : Grid}

theorem selects {a : Option Entry} {b c : Entry} (eq : winner a b = some c) :
    a = some c ∨ c = b := by
  cases a with
  | none => exact .inr (Option.some.inj eq).symm
  | some x =>
    rw [winner] at eq
    split at eq <;> cases eq <;> simp

theorem least (a : Option Entry) (b : Entry) :
    ∃ k price, winner a b = some (k,price) ∧ price ≤ b.2 ∧ ∀ c, a = some c → price ≤ c.2 := by
  cases a with
  | none => exact ⟨_,_,rfl,Int.le_refl _,fun _ h => by contradiction⟩
  | some x =>
    rw [winner]
    split
    · exact ⟨_,_,rfl,Int.le_refl _,by rintro _ h;cases h;omega⟩
    · exact ⟨_,_,rfl,by omega,by rintro _ h;cases h;omega⟩

theorem preserves (ready : Ready m a n rows) : Ready m a (n+1) (enter m a rows n) := by
  refine ⟨(size ..).trans ready.1,?_⟩
  intro u v lo hi
  obtain ⟨real,best⟩ := ready.2 u v lo hi
  rw [read _ _ ready.1 _ _ _ lo hi]
  split
  next current =>
    constructor
    · intro i price hit
      rcases selects hit with old|now
      · obtain ⟨bound,found,eq⟩ := real _ _ old
        exact ⟨by omega,found,eq⟩
      · cases now;exact ⟨by omega,current,rfl⟩
    · intro j le same
      obtain ⟨i,price,got,lower,kept⟩ := least (get rows u v) (n,m.directed n u v)
      refine ⟨_,_,got,?_⟩
      by_cases before : j < n
      · obtain ⟨k,c,hit,cost⟩ := best j before same
        exact Int.le_trans (kept _ hit) cost
      · rw [show j = n by omega];exact lower
  next other =>
    constructor
    · intro i price hit
      obtain ⟨le,seen,eq⟩ := real _ _ hit
      exact ⟨by omega,seen,eq⟩
    · intro j le same
      have ne : j ≠ n := by rintro rfl;contradiction
      exact best _ (by omega) same

def add (m : Market) (a : Array Nat) (rows : Grid) (lo : Nat) : Nat → Grid
  | 0 => rows
  | k+1 => enter m a (add m a rows lo k) (lo+k)

theorem grows {lo : Nat} (ready : Ready m a lo rows) (k : Nat) :
    Ready m a (lo+k) (add m a rows lo k) := by
  induction k with
  | zero => exact ready
  | succ k ih => exact preserves ih

end RCompress.Deflate.Describe.Transpose.Sweep

namespace RCompress.Deflate.Describe.Transpose.Sweep
open RCompress.Deflate.Dynamic

def make (s : Side) (a : Array Nat) (j i : Nat) :=
  let u := widthAt a i
  let v := widthAt a j
  if i < j ∧ 0 < u ∧ 0 < v ∧ u ≠ v then some (Ticket.mk s ⟨i,j,u,v⟩) else none

def partners (m : Market) (a : Array Nat) (rows : Grid) (j : Nat) :=
  let v := widthAt a j
  let far := ((List.range 15).map (·+1)).filterMap fun u => (get rows u v).map Prod.fst
  far ++ m.fringe j v

def offers (m : Market) (s : Side) (a : Array Nat) (rows : Grid) (j : Nat) :=
  (partners m a rows j).filterMap (make s a j)

variable {b : Books} {s : Side} {x : Ticket} {i j : Nat}

theorem sent (hit : make s (s.widths b).toArray j i = some x) : x.Valid b := by
  simp only [make] at hit
  split at hit
  next ok =>
    cases hit
    exact ⟨seen ok.2.1,seen ok.2.2.1,ok⟩
  next => contradiction

theorem exact (ok : x.Valid b) :
    make x.side (x.side.widths b).toArray x.move.j x.move.i = some x := by
  rw [make]
  simp only [present ok.1,present ok.2.1]
  exact ite_eq_left ok.2.2

theorem sound {m : Market} {rows : Grid} (mem : x ∈ offers m s (s.widths b).toArray rows j) :
    x.Valid b := by
  obtain ⟨_,_,h⟩ := List.mem_filterMap.mp mem
  exact sent h

end RCompress.Deflate.Describe.Transpose.Sweep

namespace RCompress.Deflate.Describe.Transpose.Sweep
open RCompress.Deflate.Dynamic LZ

variable {b : Books} {s : Side} {x : Ticket} {j w : Nat}

theorem limited (h : (s.widths b)[j]? = some w) : w < 16 := by
  have mem := List.mem_iff_getElem?.mpr ⟨_,h⟩
  cases s with
  | literal => exact Nat.lt_succ_of_le (b.left.2 _ mem)
  | distance => exact Nat.lt_succ_of_le (b.right.2 _ mem)

theorem far {rows : Grid} (ok : x.Valid b) (m : Market)
    (cert : Ready m (x.side.widths b).toArray (m.cut x.move.j x.move.v) rows)
    (early : x.move.i < m.cut x.move.j x.move.v) :
    ∃ y ∈ offers m x.side (x.side.widths b).toArray rows x.move.j,
      y.side = x.side ∧ m.price y.move ≤ m.price x.move := by
  let a := (x.side.widths b).toArray
  have first := limited ok.1
  have last := limited ok.2.1
  obtain ⟨leads,best⟩ := cert.2 _ _ first last
  obtain ⟨i,c,hit,cheap⟩ := best x.move.i early (present ok.1)
  obtain ⟨classed,live,eq⟩ := leads _ _ hit
  have held : i ∈ partners m a rows x.move.j := by
    apply List.mem_append.mpr
    left
    refine List.mem_filterMap.mpr ⟨x.move.u,?_,?_⟩
    · have pos := ok.2.2.2.1
      exact List.mem_map.mpr ⟨x.move.u-1,List.mem_range.mpr (by omega),by omega⟩
    · rw [show widthAt a x.move.j = x.move.v from present ok.2.1,hit];rfl
  let y : Ticket := ⟨x.side,⟨i,x.move.j,x.move.u,x.move.v⟩⟩
  have strict := Nat.lt_of_lt_of_le classed (before ..)
  have issued : make x.side a x.move.j i = some y := by
    dsimp only [make]
    rw [show widthAt a i = x.move.u from live,show widthAt a x.move.j = x.move.v from present ok.2.1]
    exact ite_eq_left ⟨strict,ok.2.2.2⟩
  refine ⟨y,List.mem_filterMap.mpr ⟨_,held,issued⟩,rfl,?_⟩
  have diff := ok.2.2.2.2.2
  change m.price ⟨i,x.move.j,x.move.u,x.move.v⟩ ≤ m.price ⟨x.move.i,x.move.j,x.move.u,x.move.v⟩
  rw [independent diff classed,independent diff early]
  rw [eq] at cheap
  exact Int.add_le_add_right cheap _

theorem covers_at {rows : Grid} {p : Prices} {ts : List Token} (ok : x.Valid b)
    (cert : let m := market p b ts x.side
            Ready m (x.side.widths b).toArray (m.cut x.move.j x.move.v) rows) :
    ∃ y ∈ offers (market p b ts x.side) x.side (x.side.widths b).toArray rows x.move.j,
      estimate p b ts y ≤ estimate p b ts x := by
  let m := market p b ts x.side
  by_cases early : x.move.i < m.cut x.move.j x.move.v
  · obtain ⟨y,mem,same,le⟩ := far ok m cert early
    exact ⟨_,mem,by rw [estimate,same];exact le⟩
  · have available : x.move.i ∈ partners m (x.side.widths b).toArray rows x.move.j := by
      apply List.mem_append.mpr
      right
      rw [present ok.2.1]
      exact near ok p ts (Nat.le_of_not_gt early)
    exact ⟨x,List.mem_filterMap.mpr ⟨_,available,exact ok⟩,Int.le_refl _⟩

end RCompress.Deflate.Describe.Transpose.Sweep

namespace RCompress.Deflate.Describe.Transpose.Sweep
open RCompress.Deflate.Dynamic LZ

def edge (m : Market) (a : Array Nat) : Nat → Nat
  | 0 => 0
  | n+1 => m.cut n (widthAt a n)

def choices (m : Market) (s : Side) (a : Array Nat) (j : Nat) :=
  offers m s a (add m a empty 0 (edge m a (j+1))) j

structure State where
  atIndex : Nat
  rows : Grid
  result : List Ticket
  admitted : Nat

def visit (m : Market) (s : Side) (a : Array Nat) (st : State) (j : Nat) :=
  let k := edge m a (j+1)
  let count := k-st.atIndex
  let next := add m a st.rows st.atIndex count
  State.mk k next (offers m s a next j ++ st.result) (st.admitted+count)

def scan (m : Market) (s : Side) (a : Array Nat) : Nat → State
  | 0 => ⟨0,empty,[],0⟩
  | n+1 => visit m s a (scan m s a n) n

theorem rising (p : Prices) (b : Books) (ts : List Token) (s : Side)
    {n : Nat} (ok : n < (s.widths b).length) :
    let m := market p b ts s
    let a := (s.widths b).toArray
    edge m a n ≤ edge m a (n+1) := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have inBounds : n < (s.widths b).length := by omega
    have here := List.getElem?_eq_getElem inBounds
    simp only [edge,present here]
    exact monotone here p ts _

theorem together (m : Market) (a : Array Nat) (i k : Nat) :
    add m a (add m a empty 0 i) i k = add m a empty 0 (i+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [add,ih,show i+k.succ = (i+k).succ by omega]
    simp only [add,Nat.zero_add]

end RCompress.Deflate.Describe.Transpose.Sweep

namespace RCompress.Deflate.Describe.Transpose.Sweep
open RCompress.Deflate.Dynamic LZ

def run (p : Prices) (b : Books) (ts : List Token) (s : Side) :=
  scan (market p b ts s) s (s.widths b).toArray (s.widths b).length

theorem invariant (p : Prices) (b : Books) (ts : List Token) (s : Side) (n : Nat)
    (valid : n ≤ (s.widths b).length) :
    let m := market p b ts s
    let a := (s.widths b).toArray
    let endAt := edge m a n
    scan m s a n =
      ⟨endAt,add m a empty 0 endAt, (List.range n).reverse.flatMap (choices m s a),endAt⟩ := by
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih =>
    have le := rising p b ts s (n := n) valid
    dsimp only at le
    rw [scan,ih (by omega),List.range_succ,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.flatMap_cons]
    simp only [visit,together,Nat.add_sub_of_le le,choices]

theorem exposes (p : Prices) (b : Books) (ts : List Token) (s : Side) :
    (run p b ts s).result =
      (List.range (s.widths b).length).reverse.flatMap
        (choices (market p b ts s) s (s.widths b).toArray) := by
  rw [run,invariant _ _ _ _ _ (Nat.le_refl _)]

theorem steps (p : Prices) (b : Books) (ts : List Token) (s : Side) :
    (run p b ts s).admitted ≤ (s.widths b).length := by
  rw [run,invariant _ _ _ _ _ (Nat.le_refl _)]
  dsimp only
  generalize (s.widths b).length = n
  cases n with
  | zero => exact Nat.le_refl _
  | succ n => exact Nat.le_succ_of_le (before ..)

end RCompress.Deflate.Describe.Transpose.Sweep

namespace RCompress.Deflate.Describe.Transpose.Sweep
open RCompress.Deflate.Dynamic LZ

theorem cap (m : Market) (s : Side) (a : Array Nat) (rows : Grid) (j : Nat) :
    (offers m s a rows j).length ≤ 15 + (m.fringe j (widthAt a j)).length := by
  apply Nat.le_trans (List.length_filterMap_le ..)
  rw [partners,List.length_append]
  exact Nat.add_le_add_right (by
    apply Nat.le_trans (List.length_filterMap_le ..)
    simp) _

theorem visits (m : Market) (s : Side) (xs : List Nat) (n : Nat) :
    ((List.range n).reverse.flatMap (choices m s xs.toArray)).length ≤
      15*n + exceptions m xs n := by
  induction n with
  | zero => simp [exceptions]
  | succ n ih =>
    have h := cap m s xs.toArray (add m xs.toArray empty 0 (edge m xs.toArray (n+1))) n
    rw [width] at h
    have sum : exceptions m xs (n+1) =
        exceptions m xs n + (m.fringe n (PrefixCode.width xs n)).length := by
      simp [exceptions,List.range_succ]
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.flatMap_cons,List.length_append,sum]
    change (choices m s xs.toArray n).length ≤ _ at h
    omega

theorem linear (p : Prices) (b : Books) (ts : List Token) (s : Side) :
    (run p b ts s).result.length ≤ 17*(s.widths b).length := by
  rw [exposes]
  apply Nat.le_trans (visits ..)
  have h := Transpose.linear b s p ts
  omega

end RCompress.Deflate.Describe.Transpose.Sweep

namespace RCompress.Deflate.Describe.Transpose.Sweep
open RCompress.Deflate.Dynamic LZ

variable {p : Prices} {b : Books} {ts : List Token} {x : Ticket}

theorem legal {s : Side} (mem : x ∈ (run p b ts s).result) : x.Valid b := by
  rw [exposes] at mem
  obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp mem
  exact sound hit

theorem cheaper (p : Prices) (ts : List Token) (ok : x.Valid b) :
    ∃ y ∈ (run p b ts x.side).result, estimate p b ts y ≤ estimate p b ts x := by
  let m := market p b ts x.side
  let a := (x.side.widths b).toArray
  let k := edge m a (x.move.j+1)
  have pre : Ready m a (m.cut x.move.j x.move.v) (add m a empty 0 k) := by
    have ready := grows (start m a) k
    rw [Nat.zero_add] at ready
    have eq : k = m.cut x.move.j x.move.v := by rw [show k = m.cut x.move.j (widthAt a x.move.j) by rfl,
      show widthAt a x.move.j = x.move.v from present ok.2.1]
    rw [← eq]
    exact ready
  obtain ⟨y,hit,le⟩ := covers_at (p := p) (ts := ts) ok pre
  rw [exposes]
  exact ⟨_,List.mem_flatMap.mpr ⟨x.move.j,List.mem_reverse.mpr
    (List.mem_range.mpr (Move.Legal.inside ok).2),hit⟩,le⟩

def candidates (p : Prices) (b : Books) (ts : List Token) :=
  (run p b ts .literal).result ++ (run p b ts .distance).result

def solve (p : Prices) (b : Books) (ts : List Token) :=
  (board p b ts).pick (candidates p b ts)

theorem safe (p : Prices) (b : Books) (ts : List Token) :
    covers p b ts (candidates p b ts) := by
  constructor
  · intro y mem;exact (List.mem_append.mp mem).elim legal legal
  · intro x ok
    obtain ⟨y,mem,le⟩ := cheaper p ts ok
    refine ⟨_,List.mem_append.mpr ?_,le⟩
    cases eq : x.side with
    | literal => rw [eq] at mem;exact Or.inl mem
    | distance => rw [eq] at mem;exact Or.inr mem

theorem minimum (p : Prices) (b : Books) (ts : List Token) : Optimal p b ts (solve p b ts) :=
  search (safe p b ts)

end RCompress.Deflate.Describe.Transpose.Sweep

namespace RCompress.Deflate.Describe.Transpose.Sweep
open RCompress.Deflate.Dynamic LZ

variable {p : Prices} {b : Books} {ts : List Token} {x : Option Ticket} {h out : Bytes}

theorem versus (path : Expands limits h ts out) (send : Sendable b ts) (ok : Optimal p b ts x)
    (offer : Option Ticket) :
    objective p (commit p b ts x) ts ≤ objective p (commit p b ts offer) ts := by
  have h := (committed path send p x).le
  cases offer with
  | none => exact h
  | some y =>
    rw [commit,decideMove]
    split
    next valid =>
      split
      · exact ok.2 y valid
      · exact h
    next => exact h

theorem matches_oracle (path : Expands limits h ts out) (send : Sendable b ts) (p : Prices) :
    objective p (commit p b ts (solve p b ts)) ts =
    objective p (commit p b ts (oracle p b ts)) ts :=
  Nat.le_antisymm (versus path send (minimum ..) _) (versus path send (Transpose.exact ..) _)

theorem count (p : Prices) (b : Books) (ts : List Token) :
    (candidates p b ts).length ≤ 17*(Joint.input b).length := by
  have a := linear p b ts .literal
  have d := linear p b ts .distance
  rw [candidates,List.length_append,Joint.input,List.length_append]
  simp only [Side.widths] at a d
  omega

theorem maximum (p : Prices) (b : Books) (ts : List Token) (ok : CountsOK b) :
    (candidates p b ts).length ≤ 5406 :=
  Nat.le_trans (count ..) (Nat.mul_le_mul_left _ (Joint.total_widths ok))

end RCompress.Deflate.Describe.Transpose.Sweep
