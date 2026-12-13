import RCompress.Formats.Deflate.Events

namespace RCompress.Deflate.Training
open LZ Wire PrefixCode RCompress.Deflate.Dynamic

/-- Smallest transmitted count allowed by the field and high symbol.
    The cap makes construction total even for non-input tokens. -/
def lastUsed (floor : Nat) (events : List Nat) := events.foldl (fun m s => max m (s+1)) floor

def extent (low high : Nat) (events : List Nat) := min high (lastUsed low events)

theorem extent_le {es : List Nat} {a k : Nat} :
    lastUsed a es ≤ k ↔ a ≤ k ∧ ∀ s ∈ es, s < k := by
  induction es generalizing a with
  | nil => simp [lastUsed]
  | cons x xs ih =>
    change lastUsed (max a (x+1)) xs ≤ k ↔ _
    rw [ih,List.forall_mem_cons,Nat.max_le]
    exact and_assoc

theorem extent_range {low high : Nat} (order : low ≤ high) (es : List Nat) :
    low ≤ extent low high es ∧ extent low high es ≤ high := by
  have le := (extent_le.mp (Nat.le_refl (lastUsed low es))).1
  exact ⟨Nat.le_min.mpr ⟨order,le⟩,Nat.min_le_left ..⟩

theorem extent_live {es : List Nat} {low high : Nat} (bounded : ∀ s ∈ es, s < high) :
    ∀ s ∈ es, s < extent low high es := by
  intro s mem
  have lowBound := (extent_le.mp (Nat.le_refl (lastUsed low es))).2 s mem
  exact Nat.lt_min.mpr ⟨bounded s mem,lowBound⟩

def llCount (ts : List Token) := extent 257 286 (left ts)
def ddCount (ts : List Token) := extent 1 30 (right ts)

theorem ll_limits (ts : List Token) : 257 ≤ llCount ts ∧ llCount ts ≤ 286 :=
  extent_range (by decide) _
theorem dd_limits (ts : List Token) : 1 ≤ ddCount ts ∧ ddCount ts ≤ 30 :=
  extent_range (by decide) _

theorem ll_room (ts : List Token) : llCount ts ≤ 2^15 :=
  Nat.le_trans (ll_limits ts).2 (by decide)
theorem dd_room (ts : List Token) : ddCount ts ≤ 2^15 :=
  Nat.le_trans (dd_limits ts).2 (by decide)

theorem train_ok {n : Nat} (room : n ≤ 2^15) (events : List Nat) :
    PM.Sparse (histogram n events) (learned 15 n events) 15 :=
  PM.sparse_ok (by decide) (Nat.le_trans (PM.active_bound _) (by simpa))

def train (ts : List Token) : Books where
  literals := learned 15 (llCount ts) (left ts)
  distances := learned 15 (ddCount ts) (right ts)
  left := (train_ok (ll_room ts) _).fits
  right := (train_ok (dd_room ts) _).fits

variable {ts : List Token} {h xs : Bytes}

theorem sizes (ts : List Token) :
    (train ts).literals.length = llCount ts ∧ (train ts).distances.length = ddCount ts :=
  ⟨(train_ok (ll_room ts) _).size.trans (histogram_size ..),
    (train_ok (dd_room ts) _).size.trans (histogram_size ..)⟩

theorem counts (ts : List Token) : CountsOK (train ts) := by
  rw [CountsOK,(sizes ts).1,(sizes ts).2]
  exact ⟨(ll_limits ts).1,(ll_limits ts).2,(dd_limits ts).1,Nat.le_trans (dd_limits ts).2 (by decide)⟩

theorem legal (ts : List Token) : Legal .complete (train ts).literals (train ts).distances := by
  have live : 256 < llCount ts := (ll_limits ts).1
  exact ⟨((train_ok (ll_room ts) (left ts)).support 256).mpr
    (occurrence.mpr ⟨live,end_used ts⟩),.inr (train_ok (ll_room ts) _).shape,
    .inr (train_ok (dd_room ts) _).shape⟩

theorem trained (valid : Expands limits h ts xs) : Ready (train ts).ll (train ts).dd ts := by
  apply ready _ valid
  · intro s mem
    exact ((train_ok (ll_room ts) (left ts)).support s).mpr
      (occurrence.mpr ⟨extent_live (left_range valid) s mem,mem⟩)
  · intro s mem
    exact ((train_ok (dd_room ts) (right ts)).support s).mpr
      (occurrence.mpr ⟨extent_live (right_range valid) s mem,mem⟩)

/-- Compare all applicable dynamic payload alphabets, including
    those transmitting additional symbols. No header price is charged. -/
theorem minimum (valid : Expands limits h ts xs) (b : Books) (ok : Ready b.ll b.dd ts) :
    (body (train ts).ll (train ts).dd ts).length ≤ (body b.ll b.dd ts).length := by
  obtain ⟨ll,dd⟩ := active b ok
  have leftBest := PrefixCode.optimal (by decide : 0 < 15) (ll_room ts)
    (extent_live (left_range valid)) b.left ll
  have rightBest := PrefixCode.optimal (by decide : 0 < 15) (dd_room ts)
    (extent_live (right_range valid)) b.right dd
  rw [body_price,body_price]
  exact Nat.add_le_add_right (Nat.add_le_add leftBest rightBest) _

def header (b : Books) := (write .complete b menu).getD []

theorem header_ok (ts : List Token) :
    HeaderSpec .complete (train ts) (header (train ts)) := by
  obtain ⟨bs,eq,head⟩ := write_exists (counts ts) (legal ts)
  rwa [header,eq,Option.getD_some]

end RCompress.Deflate.Training
