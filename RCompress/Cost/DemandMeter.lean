import RCompress.Cost.DemandCost

namespace RCompress.RMQ

structure Meter where
  bank : Bank
  data : Events := {}
  misses : Nat := 0
  deriving Inhabited

def meter (p : Plan) (n : Nat) : Meter := ⟨clear p n,{},0⟩

/-- Replay the same requests on a constant suffix vector. The first
    occurrence is detectable by the same upper-bound test. -/
def tick (p : Plan) (v : Meter) (j : Nat) :=
  let miss := if found p v.bank j then 0 else 1
  let next := (fetch p v.bank (fun _ => 0) j).1
  {v with bank := next, misses := v.misses+miss}

def count (p : Plan) (v : Meter) (j : Nat) : Nat → Meter
  | 0 => v
  | n+1 => count p (tick p v j) (j+p.group) n

def collect (p : Plan) (rs : Array Run) (i lo : Nat) (v : Meter) : Nat → Nat → Meter
  | 0,_ | _,0 => v
  | fuel+1,n+1 =>
    let m := min (read rs lo).more n
    let j := i+lo
    let r := m+1
    let a := p.front j r
    let q := p.groups j r
    let h := count p v (j+a) q
    let here := Events.mk (a+p.back j r) q 1
    collect p rs i (lo+r) {h with data := h.data.plus here} fuel (n-m)

def interval (p : Plan) (rs : Array Run) (i lo n : Nat) (v : Meter) :=
  if n < p.group then {v with data := v.data.plus ⟨n,0,n⟩}
  else collect p rs i lo v n n

theorem independent {p : Plan} {a b : Bank} {f g : Values} {start top j : Nat}
    {ids : List Nat} (left : Ledger p a f start top ids) (right : Ledger p b g start top ids)
    (q : Query p start top j) :
    found p a j ↔ found p b j := (left.log.exact _ q).trans (right.log.exact _ q).symm

theorem count_eq (p : Plan) (v : Meter) (j n : Nat) :
    (count p v j n).data = v.data ∧ (count p v j n).misses ≤ v.misses+n := by
  induction n generalizing v j with
  | zero => exact ⟨rfl,Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨eq,le⟩ := ih (tick p v j) (j+p.group)
    rw [count,eq]
    refine ⟨rfl,?_⟩
    apply Nat.le_trans le
    simp only [tick]
    split <;> omega

theorem add (x y z : Events) : (x.plus y).plus z = x.plus (y.plus z) := by
  simp [Events.plus,Nat.add_assoc]

theorem collect_eq (p : Plan) (rs : Array Run) (i lo : Nat) (v : Meter) (fuel n : Nat) :
    (collect p rs i lo v fuel n).data = v.data.plus (scan p rs i lo fuel n) ∧
    (collect p rs i lo v fuel n).misses ≤ v.misses+(scan p rs i lo fuel n).cached := by
  induction fuel generalizing v lo n with
  | zero => exact ⟨rfl,Nat.le_refl _⟩
  | succ fuel ih =>
    cases n with
    | zero => exact ⟨rfl,Nat.le_refl _⟩
    | succ n =>
      let m := min (read rs lo).more n
      let j := i+lo
      let r := m+1
      let a := p.front j r
      let q := p.groups j r
      let h := count p v (j+a) q
      let here := Events.mk (a+p.back j r) q 1
      obtain ⟨eq,le⟩ := ih (lo+r) {h with data := h.data.plus here} (n-m)
      have part : h.data = v.data ∧ h.misses ≤ v.misses+q := count_eq ..
      rw [collect,scan]
      constructor
      · exact eq.trans (by dsimp only;rw [part.1,add])
      · exact Nat.le_trans le (Nat.le_trans (Nat.add_le_add_right part.2 _)
          (by rw [Nat.add_assoc];exact Nat.le_refl _))

theorem interval_eq (p : Plan) (rs : Array Run) (i lo n : Nat) (v : Meter) :
    (interval p rs i lo n v).data = v.data.plus (events p rs i lo n) ∧
    (interval p rs i lo n v).misses ≤ v.misses+(events p rs i lo n).cached := by
  rw [interval,events]
  split
  · exact ⟨rfl,Nat.le_refl _⟩
  · exact collect_eq ..

end RCompress.RMQ
