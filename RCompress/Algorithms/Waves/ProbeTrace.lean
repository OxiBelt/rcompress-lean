import RCompress.Algorithms.Waves.BandProbes

namespace RCompress.LZ.Wave.Rebase.Search

/-- Follow the same branches, returning each queried position once. -/
def trace (test : Nat → Bool) (region : Region) (a b : Nat) : List Nat :=
  if b ≤ a then [] else
    let m := a+(b-a)/2
    let r := region m
    m :: (if test m then trace test region a (min m (max a r.1))
      else trace test region (max (m+1) (min b r.2)) b)
termination_by b-a
decreasing_by all_goals omega

theorem trace_spec (test : Nat → Bool) (region : Region) (a b : Nat) :
    (trace test region a b).length = (jump test region a b).2 ∧
    (trace test region a b).Nodup ∧
    ∀ i ∈ trace test region a b, a ≤ i ∧ i < b := by
  rw [trace,jump]
  split
  next => exact ⟨rfl,.nil,by simp⟩
  next =>
    dsimp only
    have cons (m lo high : Nat) (p : a ≤ m) (q : m < b)
        (l : a ≤ lo) (r : high ≤ b) (out : high ≤ m ∨ m < lo)
        (ih : (trace test region lo high).length = (jump test region lo high).2 ∧
          (trace test region lo high).Nodup ∧
          ∀ i ∈ trace test region lo high, lo ≤ i ∧ i < high) :
        (m :: trace test region lo high).length = (jump test region lo high).2+1 ∧
          (m :: trace test region lo high).Nodup ∧
          ∀ i ∈ m :: trace test region lo high, a ≤ i ∧ i < b := by
      rw [List.length_cons,List.nodup_cons,List.forall_mem_cons]
      exact ⟨congrArg Nat.succ ih.1,⟨fun hit => by have := ih.2.2 m hit;omega,ih.2.1⟩,
        ⟨p,q⟩,fun i hit => by have := ih.2.2 i hit;omega⟩
    split
    · exact cons _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (trace_spec _ _ _ _)
    · exact cons _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (trace_spec _ _ _ _)
termination_by b-a
decreasing_by all_goals omega

end RCompress.LZ.Wave.Rebase.Search

namespace RCompress.LZ.Wave.Rebase.Folded
open Shortcut.Bands

/-- A literal counts as one command. A match uses the run consumer. -/
def pieces (cap : Nat) : Token → Nat
  | .lit _ => 1
  | .copy d n => (generate measure cap d n (0,0)).1

def calls (cap : Nat) (ts : List Token) := (ts.map (pieces cap)).sum

def log (ts : List Token) (menu : List Mode) (f : Fee) (budget allowed : Nat) :=
  let w := Local.widest menu
  let lo := required ts
  let hi := Policy.limit ts menu allowed
  let test := fun i => decide (lo ≤ i) &&
    (Shortcut.Bands.estimate i menu f ts).any (· ≤ budget)
  Search.trace test (fun i => Bounds.band w i (hi+1) ts) lo (hi+1)

def commands (ts : List Token) (menu : List Mode) (f : Fee) (budget allowed : Nat) :=
  ((log ts menu f budget allowed).map fun i => calls i ts).sum

variable {cap : Nat} {ts : List Token} {p : Limits} {h v : Bytes}

theorem number {n d : Nat} (pos : 0 < d) (space : d ≤ cap) :
    pieces cap (.copy d n) = min (cap/d) (rounds d n) := by
  rw [pieces,fold measure pos,measured,Shortcut.Bands.length pos space]
  exact Nat.zero_add _

theorem bounds (valid : Expands p h ts v) (room : required ts ≤ cap) :
    ts.length ≤ calls cap ts ∧ calls cap ts ≤ v.length := by
  induction valid with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | @cons hist t ts a b first rest ih =>
    rw [List.length_cons,calls,List.map_cons,List.sum_cons,List.length_append,← calls]
    cases t with
    | lit x =>
      have := ih room
      rw [pieces,show a = [x] from first,List.length_singleton];omega
    | copy d n =>
      obtain ⟨limit,later⟩ := Nat.max_le.mp room
      have ⟨pos,length,yes⟩ := first
      have valid := yes.1
      have ⟨before,after⟩ := ih later
      have count := Shortcut.Bands.capped valid limit n
      rw [Shortcut.Bands.length valid limit] at count
      have low : 1 ≤ cap/d := (Nat.le_div_iff_mul_le valid).mpr (by omega)
      have r : 0 < rounds d n := by
        rw [rounds,ite_eq_right (Nat.ne_of_gt pos.2.1)]
        exact Nat.succ_pos _
      rw [number valid limit]
      omega

theorem trace (ts : List Token) (menu : List Mode) (f : Fee) (budget allowed : Nat) :
    let cs := log ts menu f budget allowed
    cs.length = (query ts menu f budget allowed).2 ∧ cs.Nodup ∧
    ∀ i ∈ cs, required ts ≤ i ∧ i < Policy.limit ts menu allowed+1 :=
  Search.trace_spec ..

end RCompress.LZ.Wave.Rebase.Folded

namespace RCompress.LZ.Wave.Rebase.Folded

theorem total {ts : List Token} {p : Limits} {h v : Bytes} (valid : Expands p h ts v)
    (menu : List Mode) (f : Fee) (budget allowed : Nat) :
    let k := (query ts menu f budget allowed).2
    let r := commands ts menu f budget allowed
    k*ts.length ≤ r ∧ r ≤ k*v.length := by
  have detail (cs : List Nat) (ok : ∀ c ∈ cs, required ts ≤ c) :
      cs.length*ts.length ≤ (cs.map (fun i => calls i ts)).sum ∧
      (cs.map (fun i => calls i ts)).sum ≤ cs.length*v.length := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have ⟨room,later⟩ := List.forall_mem_cons.mp ok
      have ⟨low,high⟩ := bounds valid room
      have ⟨a,b⟩ := ih later
      rw [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul,Nat.succ_mul];omega
  obtain ⟨count,_,range⟩ := trace ts menu f budget allowed
  dsimp only [commands]
  rw [← count]
  exact detail _ (fun i hit => (range i hit).1)

/-- Compare setup only. A common charge for consuming every byte
    does not affect this inequality. -/
theorem setup (positions runs address issue shared : Nat) :
    shared + runs*issue < shared + positions*address ↔ runs*issue < positions*address :=
  Nat.add_lt_add_iff_left

end RCompress.LZ.Wave.Rebase.Folded
