import RCompress.Formats.Shared.FusedPlan

namespace RCompress.Shared.Fused
open Wire Brotli Shared.One Split

inductive Mode
  | explicitTag
  | cacheTag
  | implicitTag
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Mode

def lastCmd (m : Mode) (r : Nat) : Command := ⟨0,r,decide (m = .implicitTag)⟩
def symbol (m : Mode) (d : Nat) := if m = .explicitTag then tag d else 0
def second (m : Mode) (d : Nat) := if m = .cacheTag then 0 else tag d
def lastTail (m : Mode) (d : Nat) := if m = .explicitTag then payload d else []
def enabled (m : Mode) (r : Nat) := m ≠ .implicitTag ∨ Band.find r copies < 16

instance (m : Mode) (r : Nat) : Decidable (m.enabled r) := by unfold enabled;infer_instance

variable {m : Mode} {d r : Nat} {dist : Code} {dict : LZ.Buffer}

theorem legal (ok : m.enabled r) (lo : 2 ≤ r) (hi : r ≤ 16777216) : (m.lastCmd r).Valid := by
  refine ⟨by change 0 < 16799810;decide,lo,show r < 16779334 by omega,?_⟩
  intro flag
  have eq : m = .implicitTag := of_decide_eq_true flag
  exact ⟨by change Band.find 0 inserts < 8;decide,ok.resolve_left (by simp [eq])⟩

theorem uses (m : Mode) (r : Nat)
    (book : Duo.Reads 64 (tag d) (m.second d) dist) :
    Uses (m.lastCmd r) dist (m.symbol d) (Duo.right (tag d) (m.second d)) := by
  cases m with
  | explicitTag | cacheTag => exact book.2.2
  | implicitTag => simp [Uses,lastCmd,symbol,second,Duo.right]

theorem reuse_distance (pos : 0 < d) (cap : d ≤ 67108860) (m : Mode) :
    (p.distance (seeded dict d).recent (m.symbol d)).run (m.lastTail d) = some (d,[]) := by
  have init := p.inverse_extra {} pos
  have high : 16 ≤ tag d := init.1
  have zero : (p.distance (seeded dict d).recent 0).run [] = some (d,[]) := by
    have val : (seeded dict d).recent.last = d := by
      simp [seeded,Recent.record,show tag d ≠ 0 by omega]
    change (if 0 < (seeded dict d).recent.last then
      pure (seeded dict d).recent.last else Grammar.reject).run [] = _
    simp [val,pos]
  cases m with
  | explicitTag =>
    have read := p.inverse_read (seeded dict d).recent pos (ordinary pos cap) []
    simp only [List.append_nil] at read
    exact read
  | implicitTag | cacheTag => exact zero

def next (m : Mode) (h : History) (d r : Nat) :=
  {grow h d r with recent := h.recent.record (m.symbol d) d}

theorem continuation {e : Environment} {cmd : Code}
    (m : Mode) (first : Step e {} d d (seeded dict d))
    (room : d ≤ e.window) (ok : m.enabled r) (lo : 2 ≤ r) (hi : r ≤ 16777216)
    (cb : Duo.Reads 704 (tagOf (q d)) (tagOf (m.lastCmd r)) cmd)
    (db : Duo.Reads 64 (tag d) (m.second d) dist) :
    Body e (Duo.tables 0 cmd dist) {} (seeded dict d) r (m.next (seeded dict d) d r)
      (part (m.lastCmd r) (Duo.right (tagOf (q d)) (tagOf (m.lastCmd r)))
        (Duo.right (tag d) (m.second d)) (m.lastTail d)) := by
  let h := seeded dict d
  let result := m.next h d r
  have available : d ≤ h.bytes.size := by unfold h; rw [first.size]; omega
  have bound : d ≤ h.available e.window := Nat.le_min.mpr ⟨room,available⟩
  have action : CopySpec e h (Fused.link e h (m.symbol d) d (m.lastCmd r).copy) result := by
    apply CopySpec.localCopy (out := LZ.periodic h.bytes.toList d r) bound
      (LZ.periodic_spec first.pos (by simpa using available)) LZ.periodic_length
    simp [grow]
  have len : result.bytes.size = h.bytes.size + (m.lastCmd r).copy := by
    simp [result,next,grow,lastCmd]
  have endState : Body e (Duo.tables 0 cmd dist) {} result 0 result [] := .endBlock rfl
  have push := Fused.push (legal ok lo hi) rfl cb.2.2 (uses m r db)
    (reuse_distance first.pos first.cap m) action len endState
  rw [Nat.add_zero,List.append_nil] at push
  exact push

end Mode
end RCompress.Shared.Fused
