import RCompress.Formats.Container.VarintCircuit

namespace RCompress.Wire.Varint.Stream.Schedule

def levels (n : Nat) := if n ≤ 1 then 0 else (n-1).log2+1

def index (xs : Bytes) (i : Nat) := xs[i]?.getD 0

def prune (q : Word.Reg) (xs : Bytes) : Gate Word.Reg Result × Bytes :=
  let p := xs.take (9-Word.width q)
  let n := p.length
  Word.emit q xs ((Network.plan (levels n) 0 n).run (index p))

end RCompress.Wire.Varint.Stream.Schedule

namespace RCompress.Wire.Varint.Stream.Schedule

theorem levels_iff (n h : Nat) : levels n ≤ h ↔ n ≤ 2^h := by
  unfold levels
  split
  next small => have := Nat.two_pow_pos h;omega
  next large =>
    have := Nat.log2_lt (k := h) (by omega : n-1 ≠ 0)
    omega

theorem source (xs : Bytes) : Network.segment (index xs) 0 xs.length = xs := by
  apply List.ext_getElem (by simp [Network.segment])
  intro i hi hj
  simp [Network.segment,index,List.getElem?_eq_getElem hj]

theorem prune_eq (q : Word.Reg) (xs : Bytes) : prune q xs = Word.batch q xs := by
  let p := xs.take (9-Word.width q)
  have room : p.length ≤ 2^4 := by unfold p;rw [List.length_take];omega
  have fit := (levels_iff p.length (levels p.length)).mp (Nat.le_refl _)
  have h := (Network.row _ 0 _ fit (index p)).1
  rw [source] at h
  change Word.emit q xs _ = Word.emit q xs (Tile.tree 4 p)
  rw [Tile.scalar 4 p room]
  exact congrArg (Word.emit q xs) h

theorem pruned {a : Bytes} (ok : Pending a) (xs : Bytes) :
    prune (Word.save a) xs = Word.scanner.feed (.need (Word.save a)) xs := by
  rw [prune_eq,Word.reduce ok]

end RCompress.Wire.Varint.Stream.Schedule

namespace RCompress.Wire.Varint.Stream.Schedule
open Word (Reg)

abbrev Answer := Gate Reg Result × Bytes

/-- Try consecutive parallel groups. A short schedule has an explicit
    fallback. In the cost model a full schedule covers the remaining cap. -/
def run : List Nat → Reg → Bytes → Answer × List Nat
  | [], q, xs => (prune q xs,[min (9-Word.width q) xs.length])
  | n::ns, q, xs =>
    let segment := xs.take n
    let lanes := min (9-Word.width q) segment.length
    match prune q segment with
    | (.need t,_) =>
      let (answer,log) := run ns t (xs.drop n)
      (answer,lanes::log)
    | (done,tail) => ((done,tail++xs.drop n),[lanes])

/-- Predicted group trace given only the stopping byte count. -/
def untilStop : List Nat → Nat → List Nat
  | [], _ => []
  | n::ns, m => if m ≤ n then [n] else n::untilStop ns (m-n)

end RCompress.Wire.Varint.Stream.Schedule

namespace RCompress.Wire.Varint.Stream.Schedule
open Word (Reg)

variable {q t : Reg} {xs tail a : Bytes}

theorem waiting (ok : Pending a) (hit : Word.scanner.feed (.need (Word.save a)) xs =
    (.need t,tail)) : Pending (a++xs) ∧ t = Word.save (a++xs) ∧ tail = [] := by
  rw [Word.trace ok] at hit
  cases e : scanner.feed (.need a) xs with
  | mk g r =>
    rw [e] at hit
    cases g with
    | need b =>
      obtain ⟨good,rfl,rfl⟩ := (before ok).mp e
      cases hit
      exact ⟨good,rfl,rfl⟩
    | _ => cases hit

theorem resume (q : Reg) (xs : Bytes) (n : Nat) :
    Word.scanner.feed (.need q) xs =
      let (g,r) := Word.scanner.feed (.need q) (xs.take n)
      Word.scanner.feed g (r++xs.drop n) := by
  simpa only [List.take_append_drop] using
    Word.scanner.resume (.need q) (xs.take n) (xs.drop n)

theorem exact (s : List Nat) (ok : Pending a) (xs : Bytes) :
    (run s (Word.save a) xs).1 = Word.scanner.feed (.need (Word.save a)) xs := by
  induction s generalizing a xs with
  | nil => exact pruned ok xs
  | cons n ns ih =>
    rw [run,pruned ok,resume _ xs n]
    cases e : Word.scanner.feed (.need (Word.save a)) (xs.take n) with
    | mk g tail =>
      cases g with
      | need t =>
        obtain ⟨p,rfl,rfl⟩ := waiting ok e
        exact ih p _
      | accept => simp [Scanner.accepted]
      | reject => simp [Scanner.rejected]

end RCompress.Wire.Varint.Stream.Schedule

namespace RCompress.Wire.Varint.Stream.Schedule

def Covers (n : Nat) (s : List Nat) : Prop := 0 ∉ s ∧ s.sum = n

def bump : List Nat → List Nat
  | [] => []
  | n::ns => (n+1)::ns

/-- All compositions of m+1, choosing a boundary or continuation
    after the first byte. -/
def schedules : Nat → List (List Nat)
  | 0 => [[1]]
  | m+1 => (schedules m).map (1::·) ++ (schedules m).map bump

end RCompress.Wire.Varint.Stream.Schedule

namespace RCompress.Wire.Varint.Stream.Schedule

variable {m : Nat} {s : List Nat}

theorem nonempty (h : Covers (m+1) s) : s ≠ [] := by
  rintro rfl
  have := h.2
  simp at this

theorem one : Covers 1 s ↔ s = [1] := by
  constructor
  · intro h
    obtain _|⟨n,ns⟩ := s
    · exact (nonempty h rfl).elim
    obtain _|⟨k,ks⟩ := ns
    · have := h.2;simpa using this
    · simp [Covers] at h
      omega
  · rintro rfl;simp [Covers]

theorem mem : s ∈ schedules m ↔ Covers (m+1) s := by
  induction m generalizing s with
  | zero => rw [schedules,List.mem_singleton,one]
  | succ m ih =>
    rw [schedules,List.mem_append,List.mem_map,List.mem_map]
    constructor
    · rintro (⟨x,h,rfl⟩ | ⟨x,h,rfl⟩)
      · have ⟨pos,len⟩ := ih.mp h
        simp [Covers,pos,len,Nat.add_comm]
      · have cp := ih.mp h
        cases x with
        | nil => exact (nonempty cp rfl).elim
        | cons k ks =>
          simp [Covers] at cp
          simp [Covers,bump,cp]
          omega
    · intro h
      cases s with
      | nil => exact (nonempty h rfl).elim
      | cons n ns =>
        simp [Covers] at h
        by_cases split : n = 1
        · subst n
          exact .inl ⟨_,ih.mpr ⟨h.1.2,by omega⟩,rfl⟩
        · refine .inr ⟨(n-1)::ns,ih.mpr ?_,?_⟩
          · simp [Covers,h.1.2];omega
          · simp [bump];omega

theorem size (m : Nat) : (schedules m).length = 2^m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [schedules,ih,Nat.pow_succ,Nat.mul_two]

end RCompress.Wire.Varint.Stream.Schedule

namespace RCompress.Wire.Varint.Stream.Schedule

variable {a : Bytes} {s : List Nat}

def calls (a xs : Bytes) := Word.scanner.calls (.need (Word.save a)) xs

theorem positive (a : Bytes) {xs : Bytes} (h : 0 < xs.length) : 0 < calls a xs := by
  cases xs with
  | nil => contradiction
  | cons => exact Nat.succ_pos _

theorem charged (ok : Pending a) (full : a.length+s.sum = 9) (xs : Bytes)
    (haveBytes : s.sum ≤ xs.length) :
    (run s (Word.save a) xs).2 = untilStop s (calls a xs) := by
  induction s generalizing a xs with
  | nil =>
    have := ok.2
    simp at full
    omega
  | cons n ns ih =>
    rw [List.sum_cons] at full haveBytes
    have room : min (9-a.length) (xs.take n).length = n := by rw [List.length_take];omega
    have l : (xs.take n).length = n := by rw [List.length_take];omega
    have r : (xs.drop n).length = xs.length-n := List.length_drop
    have total : calls a xs + (Word.scanner.feed (.need (Word.save a)) xs).2.length = xs.length :=
      Word.scanner.cost ..
    rw [resume _ xs n] at total
    rw [run,pruned ok,Word.span_eq ok,room,untilStop]
    cases e : Word.scanner.feed (.need (Word.save a)) (xs.take n) with
    | mk g tail =>
      rw [e] at total
      cases g with
      | need q =>
        obtain ⟨good,rfl,rfl⟩ := waiting ok e
        have small := good.2
        rw [List.length_append,l] at small
        have cost : calls (a++xs.take n) (xs.drop n) +
            (Word.scanner.feed (.need (Word.save (a++xs.take n))) (xs.drop n)).2.length =
            (xs.drop n).length := Word.scanner.cost ..
        have pos := positive (a++xs.take n) (xs := xs.drop n) (by omega)
        simp only [List.nil_append] at total
        have shift : calls a xs - n = calls (a++xs.take n) (xs.drop n) := by omega
        rw [ite_eq_right (by omega),shift]
        exact congrArg (n::·) (ih good (by rw [List.length_append,l];omega) _ (by omega))
      | accept =>
        simp only [Scanner.accepted,List.length_append] at total
        rw [ite_eq_left (by omega)]
      | reject =>
        simp only [Scanner.rejected,List.length_append] at total
        rw [ite_eq_left (by omega)]

end RCompress.Wire.Varint.Stream.Schedule

namespace RCompress.Wire.Varint.Stream.Schedule

def peak : List Nat → Nat
  | [] => 0
  | n::ns => max (n-1) (peak ns)

theorem safety (s : List Nat) (b : Nat) : peak s ≤ b ↔
    ∀ m, 0 < m → m ≤ s.sum → (untilStop s m).sum ≤ m+b := by
  induction s with
  | nil => simp [peak,untilStop]
  | cons n ns ih =>
    rw [peak,Nat.max_le,ih,List.sum_cons]
    constructor
    · rintro ⟨small,rest⟩ m pos fit
      rw [untilStop]
      split
      next => simp;omega
      next large =>
        have := rest (m-n) (by omega) (by omega)
        rw [List.sum_cons]
        omega
    · intro all
      constructor
      · by_cases h : n = 0
        · omega
        have first := all 1 (by decide) (by omega)
        rw [untilStop,ite_eq_left (by omega),List.sum_singleton] at first
        omega
      · intro m pos fit
        have next := all (n+m) (by omega) (by omega)
        rw [untilStop,ite_eq_right (by omega),Nat.add_sub_cancel_left,List.sum_cons] at next
        omega

theorem enough (s : List Nat) {m : Nat} (fit : m ≤ s.sum) :
    m ≤ (untilStop s m).sum ∧ (untilStop s m).sum ≤ s.sum := by
  induction s generalizing m with
  | nil => simp [untilStop];simpa using fit
  | cons n ns ih =>
    rw [List.sum_cons] at fit
    rw [untilStop,List.sum_cons]
    split
    · simp;omega
    · have := ih (m := m-n) (by omega)
      rw [List.sum_cons]
      omega

end RCompress.Wire.Varint.Stream.Schedule

namespace RCompress.Wire.Varint.Stream.Schedule

structure Score where
  lanes : Nat
  rounds : Nat
  joins : Nat
  depth : Nat
  deriving BEq, Repr, DecidableEq

def bill (groups : List Nat) : Score :=
  ⟨groups.sum,groups.length,(groups.map (· - 1)).sum,(groups.map levels).sum⟩

def total (hist s : List Nat) : Score :=
  let v := hist.map (fun m => bill (untilStop s m))
  ⟨(v.map Score.lanes).sum,(v.map Score.rounds).sum,
    (v.map Score.joins).sum,(v.map Score.depth).sum⟩

structure Point where
  s : List Nat
  score : Score
  deriving BEq, Repr

def point (hist s : List Nat) : Point := ⟨s,total hist s⟩

def better (a b : Score) : Bool :=
  a.lanes ≤ b.lanes && a.rounds ≤ b.rounds && a.joins ≤ b.joins &&
    a.depth ≤ b.depth && decide (a ≠ b)

def menu (hist : List Nat) (m limit : Nat) : List Point :=
  let scores := ((schedules m).filter (fun s => peak s ≤ limit)).map (point hist)
  scores.filter fun p => !(scores.any (fun q => better q.score p.score))

end RCompress.Wire.Varint.Stream.Schedule

namespace RCompress.Wire.Varint.Stream.Schedule

def Improves (a b : Score) := a.lanes ≤ b.lanes ∧ a.rounds ≤ b.rounds ∧
  a.joins ≤ b.joins ∧ a.depth ≤ b.depth ∧ a ≠ b

def Safe (n b : Nat) (s : List Nat) := Covers n s ∧
  ∀ m, 0 < m → m ≤ s.sum → (untilStop s m).sum ≤ m+b

def Optimal (hist : List Nat) (n b : Nat) (s : List Nat) :=
  Safe n b s ∧ ∀ r, Safe n b r → ¬Improves (total hist r) (total hist s)

theorem better_iff (a b : Score) : better a b ↔ Improves a b := by
  simp [better,Improves,and_assoc]

theorem candidates (m b : Nat) (s : List Nat) :
    s ∈ (schedules m).filter (fun t => decide (peak t ≤ b)) ↔ Safe (m+1) b s := by
  simp only [List.mem_filter,mem,decide_eq_true_eq,safety,Safe]

theorem optimal_iff (hist : List Nat) (m b : Nat) (p : Point) :
    p ∈ menu hist m b ↔ p.score = total hist p.s ∧ Optimal hist (m+1) b p.s := by
  rw [menu,List.mem_filter]
  simp only [Bool.not_eq_true',List.any_eq_false,List.mem_map,candidates]
  constructor
  · rintro ⟨⟨s,ok,rfl⟩,deny⟩
    refine ⟨rfl,ok,fun r safe yes => ?_⟩
    have no := deny (point hist r) ⟨r,safe,rfl⟩
    have got : better (point hist r).score (point hist s).score := (better_iff ..).mpr yes
    rw [got] at no
    contradiction
  · rintro ⟨quote,ok,deny⟩
    refine ⟨⟨p.s,ok,?_⟩,?_⟩
    · cases p;dsimp only at quote;exact congrArg (Point.mk _) quote.symm
    · rintro _ ⟨r,safe,rfl⟩
      rw [quote]
      exact fun h => deny r safe ((better_iff ..).mp h)

end RCompress.Wire.Varint.Stream.Schedule

namespace RCompress.Wire.Varint.Stream.Schedule

theorem price (n : Nat) :
    let c := Network.plan (levels n) 0 n
    c.probes.length = n ∧ c.joins = n-1 ∧ c.depth = levels n := by
  have fit := (levels_iff n (levels n)).mp (Nat.le_refl _)
  obtain ⟨_,seen,dep,work⟩ := Network.row _ 0 _ fit Network.missed
  have bound := Network.lower _ Tile.closed (Network.upper fit)
  exact ⟨by simp [seen],work,Nat.le_antisymm dep ((levels_iff ..).mpr bound.2.1)⟩

theorem invoice {a xs : Bytes} {s : List Nat} (ok : Pending a) (full : a.length+s.sum = 9)
    (haveBytes : s.sum ≤ xs.length) :
    bill (run s (Word.save a) xs).2 = bill (untilStop s (calls a xs)) :=
  congrArg bill (charged ok full xs haveBytes)

theorem lowest {α : Type} {n : Nat} {c : LaneCircuit α} {out : α → Bool}
    (law : ∀ xs, out (c.run xs) = Network.flag n xs) :
    n ≤ c.probes.length ∧ n-1 ≤ c.joins ∧ levels n ≤ c.depth := by
  obtain ⟨seen,dep,w⟩ := Network.lower c out law
  exact ⟨seen,by omega,(levels_iff ..).mpr dep⟩

end RCompress.Wire.Varint.Stream.Schedule

namespace RCompress.Wire.Varint.Stream.Schedule

def past (d : Nat) : List Nat → Nat
  | [] => 0
  | m::ms => if m ≤ d then past d ms else 1+past d ms

def plus (a b : Score) : Score :=
  ⟨a.lanes+b.lanes,a.rounds+b.rounds,a.joins+b.joins,a.depth+b.depth⟩

theorem more (m : Nat) (ms s : List Nat) :
    total (m::ms) s = plus (bill (untilStop s m)) (total ms s) := rfl

theorem oneEight (hist : List Nat) : total hist [1,8] =
    ⟨hist.length+8*past 1 hist,hist.length+past 1 hist,7*past 1 hist,3*past 1 hist⟩ := by
  induction hist with
  | nil => rfl
  | cons m ms ih =>
    rw [more,ih,past,List.length_cons,untilStop]
    split
    · rw [show bill [1] = ⟨1,1,0,0⟩ by decide]
      simp only [plus,Score.mk.injEq];omega
    · have eq : untilStop [8] (m-1) = [8] := by simp [untilStop]
      rw [eq,show bill [1,8] = ⟨9,2,7,3⟩ by decide]
      simp only [plus,Score.mk.injEq];omega

theorem fourFour (hist : List Nat) : total hist [4,4,1] =
    ⟨4*hist.length+4*past 4 hist+past 8 hist,hist.length+past 4 hist+past 8 hist,
     3*hist.length+3*past 4 hist,2*hist.length+2*past 4 hist⟩ := by
  induction hist with
  | nil => rfl
  | cons m ms ih =>
    rw [more,ih,past,past,List.length_cons,untilStop]
    by_cases a : m ≤ 4
    · rw [ite_eq_left a,ite_eq_left a,ite_eq_left (by omega : m ≤ 8),
        show bill [4] = ⟨4,1,3,2⟩ by decide]
      simp only [plus,Score.mk.injEq];omega
    rw [ite_eq_right a,ite_eq_right a,untilStop]
    by_cases b : m ≤ 8
    · rw [ite_eq_left b,ite_eq_left (by omega : m-4 ≤ 4),
        show bill [4,4] = ⟨8,2,6,4⟩ by decide]
      simp only [plus,Score.mk.injEq];omega
    have eq : ∀ x, untilStop [1] x = [1] := by intro x;simp [untilStop]
    rw [ite_eq_right b,ite_eq_right (by omega : ¬m-4 ≤ 4),eq,
      show bill [4,4,1] = ⟨9,3,6,4⟩ by decide]
    simp only [plus,Score.mk.injEq];omega

theorem switch (hist : List Nat) :
    Improves (total hist [4,4,1]) (total hist [1,8]) ↔
      0 < past 1 hist ∧ past 4 hist+past 8 hist ≤ past 1 hist ∧
        2*(hist.length+past 4 hist) ≤ 3*past 1 hist := by
  rw [fourFour,oneEight]
  simp only [Improves,ne_eq,Score.mk.injEq]
  omega

end RCompress.Wire.Varint.Stream.Schedule

namespace RCompress.Wire.Varint.Stream.Schedule.Tests

/-- Independently assign a bit to each of the eight gaps. -/
def cuts (mask : Nat) : List Nat := Id.run do
  let mut last := 0
  let mut seen := []
  for i in [1:10] do
    if i == 9 || mask.testBit (i-1) then
      seen := (i-last)::seen
      last := i
  return seen.reverse

def sets : List (String × List Nat) :=
  [("short",List.replicate 24 1 ++ [2,2,2,2,3,4,5,9]),
   ("near",List.replicate 12 2 ++ List.replicate 12 3 ++ [1,1,4,4,5,6,7,8]),
   ("uniform",[1,2,3,4,5,6,7,8,9]),
   ("ends",[1,9]),("full",[9]),("single",[1])]

def survey (hist s : List Nat) : Score := Id.run do
  let mut touched := 0
  let mut rounds := 0
  let mut joins := 0
  let mut depth := 0
  for m in hist do
    let mut pos := 0
    for w in s do
      if pos ≥ m then break
      pos := pos+w
      rounds := rounds+1
      joins := joins+(w-1)
      depth := depth + (if w ≤ 1 then 0 else if w ≤ 2 then 1 else
        if w ≤ 4 then 2 else if w ≤ 8 then 3 else 4)
    touched := touched+pos
  return ⟨touched,rounds,joins,depth⟩

def verify (s : List Nat) (xs : Bytes) : Bool :=
  let (answer,log) := run s 1 xs
  let result := Word.scanner.feed Word.scanner.start xs
  let m := Word.scanner.calls Word.scanner.start xs
  answer == result && log == untilStop s m && bill log == survey [m] s &&
    log.sum ≤ m+peak s && m ≤ log.sum

end RCompress.Wire.Varint.Stream.Schedule.Tests
