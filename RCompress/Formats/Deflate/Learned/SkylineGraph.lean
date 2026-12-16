import RCompress.Formats.Deflate.Learned.SkylineCalendar

namespace RCompress.Deflate.Learned.Skyline.Schedule
open LZ Wave Wave.Joint RCompress.Deflate.Dynamic JointFixed.Calendar
variable {b : Books} {w top k : Nat} {t : Token} {q : Table} {m : Method}

theorem emitted (fit : k ≤ top+1) :
    t ∈ (run b w top q m k).tokens ↔
      ∃ n, n ≤ top ∧ top+1 ≤ n+k ∧ present b n ∧
        ∃ d ∈ bucket b w top q n, Token.copy d n = t := by
  induction k with
  | zero =>
    constructor
    · intro hit;contradiction
    · rintro ⟨n,lo,hi,_⟩;omega
  | succ k ih =>
    rw [advance,List.mem_append,ih (by omega)]
    have exactGroup :
        Skyline.select b w (JointFixed.Calendar.active top q (k+1)) =
        bucket b w top q (top-k) := by
      rw [bucket,show top+1-(top-k) = k+1 by omega]
    rw [exactGroup]
    constructor
    · rintro (now|⟨n,lo,hi,got⟩)
      · split at now
        next yes => exact ⟨top-k,by omega,by omega,yes,List.mem_map.mp now⟩
        next => contradiction
      · exact ⟨n,lo,by omega,got⟩
    · rintro ⟨n,lo,hi,ok,hit⟩
      by_cases used : top+1 ≤ n+k
      · exact .inr ⟨n,lo,used,ok,hit⟩
      · obtain rfl : n = top-k := by omega
        left
        rw [ite_eq_left ok]
        exact List.mem_map.mpr hit

def copies (b : Model) (r : Request) (m : Method) (i : Nat) :=
  let t := JointFixed.Sweep.top r i
  let q := build t (JointFixed.Sweep.spans r i)
  (run b.books r.width t q m (t-2)).tokens

def literals (b : Model) (r : Request) (i : Nat) :=
  (Spans.literals r.work.restricted i).filter b.enabled

def edges (b : Model) (r : Request) (m : Method) (i : Nat) :=
  literals b r i ++ copies b r m i

variable {book : Model} {r : Request} {i : Nat}

theorem included :
    t ∈ copies book r m i ↔
      ∃ n, 3 ≤ n ∧ n ≤ JointFixed.Sweep.top r i ∧ present book.books n ∧
        ∃ d ∈ Skyline.select book.books r.width (JointFixed.Sweep.live r i n),
          Token.copy d n = t := by
  rw [copies,Schedule.emitted (by omega : JointFixed.Sweep.top r i-2 ≤ JointFixed.Sweep.top r i+1)]
  constructor
  · rintro ⟨n,lo,hi,yes,rest⟩
    exact ⟨n,by omega,lo,yes,rest⟩
  · rintro ⟨n,lo,hi,yes,rest⟩
    exact ⟨n,hi,by omega,yes,rest⟩

theorem identical (book : Model) (r : Request) (m : Method) (i : Nat) :
    edges book r m i = edges book r .scalar i := by
  simp only [edges,copies]
  rw [equal _ _ _ _ m]

end RCompress.Deflate.Learned.Skyline.Schedule
