import RCompress.Pipeline.BrotliAdvance
import RCompress.Formats.Brotli.Resume.Ready

namespace RCompress.Brotli.Resume
open Wire

/-- There is no nontrivial transition entirely inside the received
    suffix with the allotted credit. -/
def Settled (k : Nat) (c : Cursor) :=
  ∀ t a r, Step c.phase c.stage t a → c.suffix = a ++ r →
    t.demand ≤ k → c.stage = t ∧ a = []

def Delivered (k : Nat) (c : Cursor) (input : Bytes) (result : Cursor) :=
  (∃ front, Trace c.phase c.stage result.stage front ∧
    c.suffix ++ unpack input = front ++ result.suffix) ∧
    result.stage.demand ≤ k ∧ Settled k result

variable {k pos : Nat} {s t : Stage} {c next : Cursor} {a bs r : Bits} {input : Bytes}

theorem Cursor.aligned (c : Cursor) : (c.phase+c.suffix.length)%8 = 0 := by
  rw [phase];omega

theorem pause_unchanged (h : advance k s bs = .pause c) : c = ⟨s,bs⟩ := by
  rw [advance_eq,baseline] at h
  split at h
  · cases h;rfl
  · split at h
    · contradiction
    · cases h;rfl

theorem pause_settled (h : advance k s bs = .pause c) : Settled k c := by
  have eq := pause_unchanged h
  subst c
  intro t a r step split bound
  have parsed := (read_iff (Cursor.aligned ⟨s,bs⟩)).mpr ⟨_,step,split⟩
  change read s bs = some (t,r) at parsed
  change bs = _ at split
  rw [advance_eq,baseline,parsed] at h
  dsimp only at h
  by_cases progress : moves s t bs r = true
  · rw [ite_eq_left ⟨bound,progress⟩] at h
    contradiction
  · exact self step (split ▸ progress)

theorem pump_settled (k : Nat) (s : Stage) (bs : Bits) : Settled k (pump k s bs) := by
  cases h : advance k s bs with
  | pause cur => rw [paused h];exact pause_settled h
  | more t r =>
    obtain ⟨read,cap,move⟩ := advancing h
    rw [pump_more read cap move]
    exact pump_settled k t r
termination_by (k-s.produced+bs.length,s.rank)
decreasing_by apply shorter <;> assumption

theorem Settled.id (normal : Settled k c) : pump k c.stage c.suffix = c := by
  cases hit : advance k c.stage c.suffix with
  | pause cur => rw [paused hit,pause_unchanged hit]
  | more t r =>
    obtain ⟨parsed,cap,progress⟩ := advancing hit
    obtain ⟨a,step,split⟩ := (read_iff c.aligned).mp parsed
    obtain ⟨rfl,rfl⟩ := normal _ _ _ step split cap
    simp only [moves_iff,split,List.nil_append] at progress
    omega

theorem Trace.demand (trace : Trace pos s t a) : s.demand ≤ t.demand := by
  induction trace with
  | nil => exact Nat.le_refl _
  | next step _ ih => exact Nat.le_trans step.demand ih

theorem Trace.absorb (trace : Trace pos s t a) (bound : t.demand ≤ k) (rest : Bits)
    (aligned : (pos+(a ++ rest).length)%8 = 0) :
    pump k s (a ++ rest) = pump k t rest := by
  induction trace with
  | nil => rfl
  | @next pos s v dest x y step more ih =>
    rw [List.append_assoc] at aligned ⊢
    have eq := ih bound (by rw [List.length_append] at aligned;omega)
    by_cases progress : moves s v (x ++ (y ++ rest)) (y ++ rest) = true
    · have hit := (read_iff aligned).mpr ⟨_,step,rfl⟩
      rw [pump_more hit (Nat.le_trans more.demand bound) progress,eq]
    · obtain ⟨rfl,rfl⟩ := self step progress
      exact eq

theorem delivered_iff (safe : c.stage.demand ≤ k) :
    fastFeed c k input = next ↔ Delivered k c input next := by
  rw [fastFeed_eq,Cursor.feed]
  have aligned : (c.phase+(c.suffix ++ unpack input).length)%8 = 0 := by
    have := c.aligned
    rw [List.length_append,unpack_length];omega
  constructor
  · rintro rfl
    exact ⟨pump_path _ _ _ _ aligned,(pump_safe _ _ _ safe).1,pump_settled _ _ _⟩
  · rintro ⟨⟨_,trace,eq⟩,cap,normal⟩
    rw [eq] at aligned ⊢
    rw [trace.absorb cap _ aligned,normal.id]

end RCompress.Brotli.Resume
