import RCompress.Algorithms.Waves.HistorySweep
import RCompress.Algorithms.Waves.HistoryBreakpoints

namespace RCompress.LZ.Wave.Rebase.History

structure State (α : Type) where
  previous : List α := []
  output : List (Label (Nat × α)) := []
  calls : Nat := 0
  peak : Nat := 0
  pairs : Nat := 0

variable {α : Type} [DecidableEq α] (g : Metric α)

def push (s : State α) (c : Nat) (now : List (Label α)) : State α :=
  let fresh := now.filter fun z => decide (z.price ∉ s.previous)
  ⟨now.map Label.price, (fresh.map (stamp c)).reverse ++ s.output, s.calls+1,
    max s.peak (s.previous.length+now.length),s.pairs+s.previous.length*now.length⟩

def collect (ts : List Token) (menu : List Mode) (cs : List Nat) (s : State α) :=
  cs.foldl (fun acc c => push acc c (rows g ts menu c)) s

def scan (ts : List Token) (menu : List Mode) (hi : Nat) :=
  collect g ts menu (Bounds.keys (Local.widest menu) hi ts) {}

theorem restore (ts : List Token) (menu : List Mode) (w hi start : Nat)
    (old : List (Label α)) (s : State α) (same : s.previous = old.map Label.price) :
    (collect g ts menu (Bounds.walk w (hi+1) ts start) s).output.reverse =
      s.output.reverse ++ sweep g ts menu w hi start old := by
  rw [Bounds.walk,sweep]
  by_cases live : start ≤ hi
  · rw [ite_eq_left (Nat.lt_succ_of_le live),ite_eq_left live]
    let now := rows g ts menu start
    let nxt := max (start+1) (Bounds.band w start (hi+1) ts).2
    rw [collect,List.foldl_cons,← collect,restore ts menu w hi nxt now _ rfl]
    simp only [push,same,now,nxt,novel,List.reverse_append,List.reverse_reverse,List.append_assoc]
  · rw [ite_eq_right (show ¬start < hi+1 by omega),ite_eq_right live,List.append_nil]
    rfl
termination_by hi+1-start
decreasing_by omega

theorem output (ts : List Token) (menu : List Mode) (hi : Nat) :
    (scan g ts menu hi).output.reverse = frontier g ts menu hi :=
  restore g ts menu _ hi (required ts) [] {} rfl

end RCompress.LZ.Wave.Rebase.History

namespace RCompress.LZ.Wave.Rebase.History

variable {α : Type} [DecidableEq α] (g : Metric α)

structure Bounded (s : State α) (b : Nat) : Prop where
  last : s.previous.length ≤ b
  initial : s.calls = 0 → s.previous.length = 0
  peak : s.peak ≤ 2*b
  pairs : s.pairs ≤ (s.calls-1)*(b*b)
  stored : s.output.length ≤ s.calls*b

variable {b : Nat} {s : State α} {now : List (Label α)}

theorem pushBound (old : Bounded s b) (small : now.length ≤ b) (c : Nat) :
    Bounded (push s c now) b := by
  obtain ⟨last,empty,peak,pairs,stored⟩ := old
  constructor
  · simpa [push] using small
  · intro h;cases h
  · exact Nat.max_le.mpr ⟨peak,by omega⟩
  · change s.pairs+s.previous.length*now.length ≤ (s.calls+1-1)*(b*b)
    rw [Nat.add_sub_cancel]
    by_cases first : s.calls = 0
    · rw [empty first,Nat.zero_mul,Nat.add_zero,first]
      simpa [first] using pairs
    have enough := Nat.mul_le_mul last small
    rw [Nat.sub_mul,Nat.one_mul] at pairs
    have large := Nat.le_mul_of_pos_left (b*b) (show 0 < s.calls by omega)
    omega
  · have h := List.length_filter_le (fun z : Label α => decide (z.price ∉ s.previous)) now
    simp only [push,List.length_append,List.length_reverse,List.length_map,Nat.succ_mul]
    omega

end RCompress.LZ.Wave.Rebase.History

namespace RCompress.LZ.Wave.Rebase.History

variable {α : Type} [DecidableEq α] (g : Metric α)
    {ts : List Token} {menu : List Mode} {s : State α} {b hi : Nat}

theorem steps (cs : List Nat) (init : Bounded s b)
    (bound : ∀ c ∈ cs, (rows g ts menu c).length ≤ b) :
    Bounded (collect g ts menu cs s) b ∧ (collect g ts menu cs s).calls = s.calls+cs.length := by
  induction cs generalizing s with
  | nil => exact ⟨init,rfl⟩
  | cons c cs ih =>
    obtain ⟨small,rest⟩ := List.forall_mem_cons.mp bound
    rw [collect,List.foldl_cons,← collect]
    have ⟨ok,eq⟩ := ih (pushBound init small c) rest
    refine ⟨ok,?_⟩
    rw [eq,List.length_cons]
    simp only [push];omega

theorem bounded {p : Limits} {h out : Bytes} (valid : Expands p h ts out)
    (bound : ∀ c, required ts ≤ c → c ≤ hi → (rows g ts menu c).length ≤ b) :
    let s := scan g ts menu hi
    Bounded s b ∧ s.calls ≤ min (max (Local.widest menu) 1) (hi+1-required ts) := by
  let ks := Bounds.keys (Local.widest menu) hi ts
  have init : Bounded ({} : State α) b :=
    ⟨Nat.zero_le _,fun _ => rfl,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  have control : ∀ c ∈ ks, (rows g ts menu c).length ≤ b := by
    intro c hit
    obtain ⟨l,u,_⟩ := (Bounds.keys_iff valid).mp hit
    exact bound c l u
  have ⟨ok,eq⟩ := steps g ks init control
  refine ⟨ok,?_⟩
  have len := Bounds.count valid (Local.widest menu) hi
  change (collect g ts menu ks {}).calls ≤ _
  rw [eq,show ({} : State α).calls = 0 from rfl,Nat.zero_add]
  exact len

theorem coverWidth {w : Nat} (width : ∀ m ∈ menu, m.width ≤ w) :
    Local.widest menu ≤ w := by
  have aux (n : Nat) (le : n ≤ w) : menu.foldl (fun x m => max x m.width) n ≤ w := by
    induction menu generalizing n with
    | nil => exact le
    | cons m ms ih =>
      have ⟨low,rest⟩ := List.forall_mem_cons.mp width
      exact ih rest _ (Nat.max_le.mpr ⟨le,low⟩)
  exact aux 0 (Nat.zero_le _)

theorem dyadic {p : Limits} {h out : Bytes} (valid : Expands p h ts out) (hi r : Nat) :
    let s := scan Profile.depth ts (Profile.menu r) hi
    Bounded s (r+1) ∧ s.calls ≤ 2^r := by
  have small : ∀ c, required ts ≤ c → c ≤ hi →
      (rows Profile.depth ts (Profile.menu r) c).length ≤ r+1 := by
    intro c _ _
    have h := Profile.peaks r (Shortcut.program c ts)
    rw [Profile.profile,List.length_map] at h
    rw [rows,Local.frontier,Local.recovered _ (Shortcut.accurate c valid)]
    exact h
  obtain ⟨ok,num⟩ := bounded Profile.depth valid small
  have width : Local.widest (Profile.menu r) ≤ 2^r :=
    coverWidth fun _ yes => Nat.le_of_eq (Profile.options.mp yes).1
  have pos : 0 < 2^r := Nat.pow_pos (by decide)
  exact ⟨ok,by omega⟩

end RCompress.LZ.Wave.Rebase.History
