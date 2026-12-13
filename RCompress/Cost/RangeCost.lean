import RCompress.Algorithms.SegmentScan

namespace RCompress.RMQ

structure Events where
  singles : Nat := 0
  cached : Nat := 0
  prices : Nat := 0
  deriving Repr, BEq, Inhabited

def Events.plus (x y : Events) : Events :=
  ⟨x.singles+y.singles,x.cached+y.cached,x.prices+y.prices⟩

def Events.loads (x : Events) := x.singles+x.cached

def Events.Exact (p : Plan) (n : Nat) (x : Events) :=
  x.loads+(p.group-1)*x.cached = n ∧ x.prices ≤ n

def scan (p : Plan) (runs : Array Run) (i lo : Nat) : Nat → Nat → Events
  | 0,_ | _,0 => {}
  | fuel+1,n+1 =>
    let m := min (read runs lo).more n
    let j := i+lo
    let r := m+1
    let here := Events.mk (p.front j r+p.back j r) (p.groups j r) 1
    here.plus (scan p runs i (lo+r) fuel (n-m))

def events (p : Plan) (runs : Array Run) (i lo n : Nat) :=
  if n < p.group then Events.mk n 0 n else scan p runs i lo n n

theorem Events.add {p : Plan} {x y : Events} {m n : Nat} (a : Exact p m x) (b : Exact p n y) :
    Exact p (m+n) (x.plus y) := by
  simp only [Exact,plus,loads,Nat.mul_add] at *
  omega

theorem scan_exact (p : Plan) (runs : Array Run) (i lo fuel n : Nat) (h : n ≤ fuel) :
    Events.Exact p n (scan p runs i lo fuel n) := by
  induction fuel generalizing lo n with
  | zero =>
    have : n = 0 := by omega
    subst n;simp [Events.Exact,scan,Events.loads]
  | succ fuel ih =>
    cases n with
    | zero => simp [Events.Exact,scan,Events.loads]
    | succ n =>
      let m := min (read runs lo).more n
      have low : m ≤ n := Nat.min_le_right ..
      have a : Events.Exact p (m+1)
          ⟨p.front (i+lo) (m+1)+p.back (i+lo) (m+1),p.groups (i+lo) (m+1),1⟩ := by
        have eq := p.saving (i+lo) (m+1)
        simp only [Events.Exact,Events.loads,Plan.reads] at *
        omega
      have b := ih (lo+(m+1)) (n-m) (by omega)
      have e := Events.add a b
      rw [show m+1+(n-m) = n+1 by omega] at e
      exact e

theorem events_exact (p : Plan) (runs : Array Run) (i lo n : Nat) :
    Events.Exact p n (events p runs i lo n) := by
  rw [events]
  split
  · simp [Events.Exact,Events.loads]
  · exact scan_exact _ _ _ _ _ _ (Nat.le_refl _)

namespace Plan

def merges (p : Plan) : Nat → Nat
  | 0 => 0
  | n+1 => merges p n + if p.more n = 0 then 0 else 1

def writes (p : Plan) : Nat → Nat
  | 0 => 0
  | n+1 => writes p n + if p.aligned n then 1 else 0

theorem last_iff (p : Plan) (i : Nat) : p.more i = 0 ↔ p.group ∣ i+1 := by
  have := Nat.mod_lt i p.positive
  rw [more,Nat.dvd_iff_mod_eq_zero]
  by_cases h : i%p.group+1 < p.group
  · have one : 1 < p.group := by omega
    rw [Nat.add_mod,Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt h]
    omega
  · have eq : i+1 = p.group*(i/p.group+1) := by
      rw [Nat.mul_succ];have := Nat.div_add_mod i p.group;omega
    rw [eq,Nat.mul_mod_right];omega

theorem merges_eq (p : Plan) (n : Nat) : p.merges n = n - n/p.group := by
  induction n with
  | zero => simp [merges]
  | succ n ih =>
    have := Nat.div_le_self n p.group
    rw [merges,ih,Nat.succ_div]
    simp only [p.last_iff n]
    split <;> omega

theorem writes_eq (p : Plan) (n : Nat) : p.writes (n+1) = n/p.group+1 := by
  induction n with
  | zero => simp [writes,aligned]
  | succ n ih =>
    rw [writes,ih,Nat.succ_div]
    simp only [aligned,Nat.dvd_iff_mod_eq_zero]
    split <;> omega

theorem beats (p : Plan) (n : Nat) {x : Events} (m : Nat) (e : Events.Exact p m x) :
    x.loads + p.merges (n+1) ≤ m ↔ n+1-(n+1)/p.group ≤ (p.group-1)*x.cached := by
  rw [merges_eq]
  have := e.1
  omega

end Plan
end RCompress.RMQ
