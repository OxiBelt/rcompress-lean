import RCompress.Formats.Deflate.ExchangePrice

namespace RCompress.Deflate.Describe.Transpose
open Pulse.Flank

/-- Length of the final run in the prefix ending just before a position. -/
def extent (a : Array Site) : Nat → Nat
  | 0 => 0
  | i+1 => match a[i]? with
    | none => 0
    | some s => s.offset+1

def Market.run (m : Market) (j : Nat) := min j (max 1 (extent m.positions (m.start+j)))

def Market.same (m : Market) (j v : Nat) := toLeft m.positions (m.start+j) v

def Market.cut (m : Market) (j v : Nat) :=
  if m.same j v = 0 then j - m.run j else j - m.same j v - 1

def Market.fringe (m : Market) (j v : Nat) :=
  if m.same j v = 0 then List.range' (m.cut j v) (m.run j)
  else [m.cut j v]

theorem clipped (m : Market) (j : Nat) : m.run j ≤ j := Nat.min_le_left ..

theorem before (m : Market) (j v : Nat) : m.cut j v ≤ j := by
  rw [Market.cut];split <;> omega

theorem prior_length (a : Array Site) (i w : Nat) : toLeft a i w ≤ extent a i := by
  cases i with
  | zero => exact Nat.le_refl _
  | succ i =>
    rw [toLeft,extent]
    cases a[i]? with
    | none => exact Nat.le_refl _
    | some s => dsimp only;split <;> omega

theorem end_size {xs : List Nat} {j v : Nat} (hit : xs[j]? = some v) :
    extent (table xs) (j+1) = toLeft (table xs) j v + 1 := by
  have inside := (List.getElem?_eq_some_iff.mp hit).choose
  obtain ⟨s,found,ok⟩ := complete inside
  have eq := observed ok
  rw [hit] at eq
  have same : extent (table xs) (j+1) = toLeft (table xs) (j+1) v := by
    rw [extent,toLeft,found]
    dsimp only
    rw [← Option.some.inj eq,ite_eq_left rfl]
  rw [same,left _ _ _ (by omega),left _ _ _ (by omega)]
  have take : xs.take (j+1) = xs.take j ++ [v] := by
    have e := (factor hit v).1
    conv => lhs;rw [← e]
    rw [List.take_append,List.take_of_length_le (by rw [List.length_take];omega),
      List.length_take,Nat.min_eq_left (by omega),show j+1-j = 1 by omega]
    rfl
  rw [take,back,back,List.reverse_append]
  change span v (v::(xs.take j).reverse) = _
  rw [span,ite_eq_left rfl]

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose
open Pulse.Flank

variable {m : Market} {i j u v : Nat}

theorem previous (m : Market) (j u v : Nat) (diff : u ≠ v) (pos : 0 < m.same j v) :
    m.same j u = 0 := by
  unfold Market.same at *
  generalize m.start+j = k at *
  cases k with
  | zero => contradiction
  | succ k =>
    rw [toLeft] at pos ⊢
    generalize m.positions[k]? = seen at *
    cases seen with
    | none => rfl
    | some s =>
      simp only at pos ⊢
      split at pos
      next eq => rw [ite_eq_right (by omega)]
      next => contradiction

theorem separate (diff : u ≠ v) (far : i < m.cut j v) :
    m.same j v < m.start+j-(m.start+i)-1 ∧
    m.same j u ≤ m.start+j-(m.start+i)-1 := by
  rw [Market.cut] at far
  split at far
  next first =>
    have cap := prior_length m.positions (m.start+j) u
    change m.same j u ≤ _ at cap
    unfold Market.run at far
    omega
  next after =>
    rw [previous m j u v diff (by omega)]
    omega

theorem independent (diff : u ≠ v) (far : i < m.cut j v) :
    m.price ⟨i,j,u,v⟩ = m.directed i u v + m.directed j v u := by
  obtain ⟨lt,le⟩ := separate diff far
  unfold Market.same at lt le
  simp only [Market.price,pair,second,ite_eq_right (Nat.ne_of_lt lt),
    Nat.min_eq_right le,Move.delta,Market.directed,single]
  omega

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose
open Pulse.Flank RCompress.Deflate.Dynamic LZ

variable {b : Books} {s : Side} {m : Move}

theorem stop_before {xs : List Nat} {i j u v : Nat}
    (left : xs[i]? = some u) (lt : i < j) (diff : u ≠ v) :
    back v (xs.take j) ≤ j-i-1 := by
  have h := (prefix_pair left lt 0).1
  rw [h,across]
  rw [ite_eq_right (by simp [diff]),Nat.add_zero]
  apply Nat.le_trans (back_le ..)
  rw [middle,List.length_take];omega

theorem interrupted (ok : m.Legal (s.widths b)) (p : Prices) (ts : List Token) :
    (market p b ts s).same m.j m.v ≤ m.j-m.i-1 := by
  have whole := (overall (b := b) (x := ⟨s,m⟩) ok).1
  have limit := Nat.le_of_lt whole.inside.2
  have stop := stop_before whole.1 whole.2.2.1 whole.2.2.2.2.2
  simp only [Ticket.global,Move.add] at stop limit
  simp only [market,Market.same,left _ _ _ limit]
  omega

theorem near (ok : m.Legal (s.widths b)) (p : Prices) (ts : List Token)
    (late : (market p b ts s).cut m.j m.v ≤ m.i) :
    m.i ∈ (market p b ts s).fringe m.j m.v := by
  have stop := interrupted ok p ts
  have lt := ok.2.2.1
  have cap := clipped (market p b ts s) m.j
  rw [Market.cut] at late
  rw [Market.fringe,Market.cut]
  split
  next eq =>
    rw [ite_eq_left eq] at late
    apply List.mem_range'.mpr
    refine ⟨m.i - (m.j - (market p b ts s).run m.j),by omega,?_⟩
    rw [Nat.one_mul];omega
  next ne =>
    rw [List.mem_singleton]
    split at late <;> omega

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose
open Pulse.Flank RCompress.Deflate.Dynamic LZ

variable {b : Books} {s : Side} {j v : Nat}

theorem absolute (hit : (s.widths b)[j]? = some v) :
    (Joint.input b)[s.start b+j]? = some v := by
  cases s with
  | literal =>
    have le : j < b.literals.length := (List.getElem?_eq_some_iff.mp hit).choose
    rw [Side.start,Nat.zero_add,Joint.input,List.getElem?_append_left le]
    exact hit
  | distance =>
    rw [Side.start,Joint.input,List.getElem?_append_right (Nat.le_add_right ..),
      Nat.add_sub_cancel_left]
    exact hit

theorem advance (hit : (s.widths b)[j]? = some v) (p : Prices) (ts : List Token) :
    let m := market p b ts s
    m.run (j+1) = min (j+1) (m.same j v + 1) := by
  simp only [Market.run,market,← Nat.add_assoc,Market.same]
  rw [end_size (absolute hit),Nat.max_eq_right (by omega)]

theorem debit (hit : (s.widths b)[j]? = some v) (p : Prices) (ts : List Token) :
    let m := market p b ts s
    (m.fringe j v).length + m.run (j+1) ≤ m.run j + 2 := by
  let m := market p b ts s
  have adj := advance hit p ts
  change m.run (j+1) = min (j+1) (m.same j v + 1) at adj
  have le : m.same j v ≤ extent m.positions (m.start+j) := prior_length ..
  change (m.fringe j v).length + m.run (j+1) ≤ m.run j + 2
  rw [Market.fringe,adj]
  split
  · rw [List.length_range'];omega
  · rw [List.length_singleton,Market.run];omega

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose
open RCompress.Deflate.Dynamic LZ PrefixCode

def exceptions (m : Market) (ws : List Nat) (n : Nat) :=
  ((List.range n).map fun j => (m.fringe j (width ws j)).length).sum

theorem prefix_cost (b : Books) (s : Side) (p : Prices) (ts : List Token) (n : Nat)
    (ok : n ≤ (s.widths b).length) :
    let m := market p b ts s
    exceptions m (s.widths b) n + m.run n ≤ 2*n := by
  let m := market p b ts s
  change exceptions m (s.widths b) n + m.run n ≤ 2*n
  induction n with
  | zero => simp [exceptions,Market.run]
  | succ n ih =>
    have hit : (s.widths b)[n]? = some (width (s.widths b) n) := by
      rw [width,List.getElem?_eq_getElem (by omega)];rfl
    have cap := debit hit p ts
    change (m.fringe n (width (s.widths b) n)).length + m.run (n+1) ≤ m.run n + 2 at cap
    have sum : exceptions m (s.widths b) (n+1) =
        exceptions m (s.widths b) n + (m.fringe n (width (s.widths b) n)).length := by
      simp [exceptions,List.range_succ]
    rw [sum]
    have := ih (by omega)
    omega

theorem linear (b : Books) (s : Side) (p : Prices) (ts : List Token) :
    exceptions (market p b ts s) (s.widths b) (s.widths b).length ≤ 2*(s.widths b).length := by
  exact Nat.le_trans (Nat.le_add_right ..) (prefix_cost b s p ts _ (Nat.le_refl _))

theorem block (b : Books) (p : Prices) (ts : List Token) (ok : CountsOK b) :
    exceptions (market p b ts .literal) b.literals b.literals.length +
    exceptions (market p b ts .distance) b.distances b.distances.length ≤ 636 := by
  have left := linear b .literal p ts
  have right := linear b .distance p ts
  simp only [Side.widths] at left right
  unfold CountsOK at ok
  omega

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose
open RCompress.Deflate.Dynamic LZ

theorem monotone {s : Side} {b : Books} {j u : Nat} (hit : (s.widths b)[j]? = some u)
    (p : Prices) (ts : List Token) (v : Nat) :
    let m := market p b ts s
    m.cut j u ≤ m.cut (j+1) v := by
  let m := market p b ts s
  have first : m.run (j+1) = min (j+1) (m.same j u + 1) := advance hit p ts
  have second : extent m.positions (m.start+(j+1)) = m.same j u + 1 := by
    dsimp only [m,market,Market.same]
    rw [← Nat.add_assoc,end_size (absolute hit)]
  have small : m.same (j+1) v ≤ extent m.positions (m.start+(j+1)) := prior_length ..
  have one : 1 ≤ j → 1 ≤ m.run j := by unfold Market.run;omega
  change m.cut j u ≤ m.cut (j+1) v
  rw [Market.cut,Market.cut,first]
  split <;> split <;> omega

namespace Cases

def window (n : Nat) := [9] ++ List.replicate n 10 ++ [9]

def testMarket (xs : List Nat) (p : Prices) : Market :=
  ⟨p,Pulse.Flank.table xs,0,#[]⟩

theorem long_tail : exceptions (testMarket (window 12) (rates 1)) (window 12) 14 = 24 := by
  decide +kernel

end Cases
end RCompress.Deflate.Describe.Transpose
