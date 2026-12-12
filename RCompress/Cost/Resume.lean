import RCompress.Cost.BrotliRank
import RCompress.Pipeline.BrotliAdvance

namespace RCompress.Brotli.Resume
open Wire

/-- One unit per successful transition and one for the terminal pause
    of each call. This is deliberately silent about work inside a step. -/
def tests (k : Nat) (s : Stage) (bs : Bits) : Nat :=
  match _step : advance k s bs with
  | .pause _ => 1
  | .more t r => tests k t r + 1
termination_by (k-s.produced+bs.length,s.rank)
decreasing_by
  obtain ⟨hit,ok,progress⟩ := advancing _step
  exact shorter hit ok progress

def potential (k : Nat) (c : Cursor) :=
  33587682*(k-c.stage.produced + c.suffix.length) + c.stage.rank

theorem amortized (k : Nat) (s : Stage) (bs : Bits) (range : Bounded s) :
    Bounded (pump k s bs).stage ∧
    tests k s bs + potential k (pump k s bs) ≤ 1 + potential k ⟨s,bs⟩ := by
  rw [tests]
  split
  next cur stop =>
    have eq : cur = ⟨s,bs⟩ := by
      rw [advance_eq,baseline] at stop
      split at stop
      · cases stop;rfl
      · split at stop
        · contradiction
        · cases stop;rfl
    rw [paused stop,eq]
    exact ⟨range,Nat.le_refl _⟩
  next t r next =>
    obtain ⟨hit,ok,progress⟩ := advancing next
    have alignment : (8-bs.length%8+bs.length)%8 = 0 := by omega
    obtain ⟨a,step,eq⟩ := (read_iff alignment).mp hit
    have smaller : potential k ⟨t,r⟩ < potential k ⟨s,bs⟩ := by
      have := rank_cap (step.bounded range)
      have move := moves_iff.mp progress
      have := step.grows
      have := t.le
      have len := congrArg List.length eq
      rw [List.length_append] at len
      simp only [potential]
      omega
    rw [pump_more hit ok progress]
    obtain ⟨safe,cost⟩ := amortized k t r (step.bounded range)
    exact ⟨safe,by omega⟩
termination_by (k-s.produced+bs.length,s.rank)
decreasing_by apply shorter <;> assumption

def work (k : Nat) (c : Cursor) : List Bytes → Nat
  | [] => 0
  | x::xs => tests k c.stage (c.suffix ++ unpack x) + work k (c.feed k x) xs

theorem sum (k : Nat) (c : Cursor) (xs : List Bytes) (ok : Bounded c.stage) :
    work k c xs + potential k (c.chunks k xs) ≤
      xs.length + potential k c + 33587682*(8*xs.flatten.length) := by
  induction xs generalizing c with
  | nil => simp [work,Cursor.chunks]
  | cons a rest ih =>
    obtain ⟨next,cost⟩ := amortized k c.stage (c.suffix ++ unpack a) ok
    have more := ih (c.feed k a) next
    have inlet : potential k ⟨c.stage,c.suffix ++ unpack a⟩ =
        potential k c + 33587682*(8*a.length) := by
      simp only [potential,List.length_append,unpack_length]
      omega
    rw [inlet] at cost
    change _ + potential k (c.feed k a) ≤ _ at cost
    rw [work,Cursor.chunks,List.foldl_cons,← Cursor.chunks,List.length_cons,List.flatten_cons,
      List.length_append]
    omega

theorem total (ctx : ContextTables) (src : Sources) (ext : Bool) (k : Nat) (xs : List Bytes) :
    let initial := start ctx src ext
    let finalState := initial.chunks k xs
    work k initial xs ≤ xs.length + 33587682 * (8*xs.flatten.length + finalState.stage.produced) := by
  have bill := sum k (start ctx src ext) xs (by trivial)
  have zero : potential k (start ctx src ext) = 33587682*k := by
    simp [potential,start,Stage.produced,Stage.rank]
  rw [zero] at bill
  unfold potential at bill
  dsimp only
  omega

end RCompress.Brotli.Resume
