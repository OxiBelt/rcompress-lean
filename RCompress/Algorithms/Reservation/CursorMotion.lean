import RCompress.Algorithms.Reservation.PendingCharge

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Study

inductive Motion where
  | wait (u : State) (r : Bits)
  | next (d : Buffer.Control) (u : State) (r : Bits)

def opening : State → Bool
  | .start .. => true
  | _ => false

def schedule (q : Settings) (first : Bool) (c : Buffer.Control) (v : State) :=
  if first then Buffer.init (q.plan v.window) else c

/-- Save just the start flag before passing the old arrays to advance. -/
def step (q : Settings) (c : Buffer.Control) (u : State) (input : Bits) :=
  let first := opening u
  match Rolling.advance q.limit u input with
  | .pause v r => Motion.wait v r
  | .more v r => Motion.next (schedule q first c v) v r

variable {q : Settings} {c : Buffer.Control} {w : Nat} {sent : Bytes}
    {b : Bank} {h : History} {e : Environment}
    {u v : State} {s t : Resume.Stage} {bs r : Bits}
    {d : Buffer.Control}

theorem order (q : Settings) (c : Buffer.Control) (u v : State) :
    schedule q (opening u) c v = enter q u c v := by cases u <;> rfl

theorem go (live : Growth.Live q c u) (next : step q c u bs = .next d v r) :
    Rolling.read u bs = some (v,r) ∧ v.demand ≤ q.limit ∧ Rolling.progress u v bs r ∧
      d = enter q u c v := by
  rw [step,advanceEq live,baseline] at next
  cases hit : Rolling.read u bs with
  | none => rw [hit] at next;contradiction
  | some pair =>
    obtain ⟨a,l⟩ := pair
    rw [hit] at next
    by_cases gate : a.demand ≤ q.limit ∧ Rolling.progress u a bs l
    · simp only [gate] at next
      cases next
      exact ⟨rfl,gate.1,gate.2,order ..⟩
    · simp [gate] at next

theorem stop (live : Growth.Live q c u) (wait : step q c u bs = .wait v r) :
    u = v ∧ bs = r ∧ drive q c u bs live = ⟨c,u,bs,live⟩ := by
  rw [step,advanceEq live,baseline] at wait
  cases hit : Rolling.read u bs with
  | none =>
    rw [hit] at wait
    cases wait
    rw [drive]
    split
    · exact ⟨rfl,rfl,rfl⟩
    next got => rw [hit] at got;contradiction
  | some pair =>
    obtain ⟨a,l⟩ := pair
    rw [hit] at wait
    by_cases gate : a.demand ≤ q.limit ∧ Rolling.progress u a bs l
    · simp [gate] at wait
    · simp only [gate,↓reduceIte] at wait
      cases wait
      rw [drive]
      split
      · exact ⟨rfl,rfl,rfl⟩
      next read =>
        rw [hit] at read
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
        split
        · contradiction
        · exact ⟨rfl,rfl,rfl⟩

end Study

end RCompress.Brotli.Growth
