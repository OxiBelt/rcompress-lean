import RCompress.Formats.Zstd.Joint.PhysicalBlock
import RCompress.Algorithms.Waves.PlainIssues

namespace RCompress.Zstd.Joined.Stored.Wire
open LZ LZ.Wave LZ.Wave.Joint

abbrev Coded := Solution Compact.Position Unit

inductive Action where
  | plain
  | compressed (plan : Coded)
  deriving Repr, DecidableEq

/-- Count a transmitted block including its three-byte header. -/
def fee (r : Request) : Action → Price
  | .plain => ((selectBlock true r.source).bytes.length,Direct.Immediate.issues r.width r.source)
  | .compressed x => (3+(view x).1,(view x).2)

def emit (r : Request) (old : Tracks) (last : Bool) : Action → Block × Tracks
  | .plain => (selectBlock last r.source,old)
  | .compressed x =>
    let o := offer old x.tokens
    (o.block last,o.next)

def direct (r : Request) : Action → Option Bytes
  | .plain =>
    let ops := Direct.Immediate.ops r.source
    perform [Direct.mode r.width] [] ops (Direct.plan r.width ops)
  | .compressed x => x.run r.width r.work.cap []

def smaller (r : Request) (x : Coded) :=
  decide ((view x).1 < (selectBlock true r.source).payload.length)

def menu (s : Provider) (r : Request) :=
  Action.plain :: (((s.search r).filter (smaller r)).map Action.compressed)

variable {r : Request} {s : Provider} {x : Coded} {a : Action}

theorem contains : Action.compressed x ∈ menu s r ↔
    x ∈ s.search r ∧ (view x).1 < (selectBlock true r.source).payload.length := by
  simp [menu,smaller]

theorem plain_cost (xs : Bytes) (last : Bool) :
    (selectBlock last xs).bytes.length = (selectBlock true xs).bytes.length := by
  rw [Block.length,Block.length]
  unfold selectBlock;split <;> rfl

theorem fits (small : r.source.length ≤ 131072) (inside : Action.compressed x ∈ menu s r) :
    (view x).1 ≤ 131072 := by
  have low := (contains.mp inside).2
  have plain := select_no_larger true r.source
  rw [Block.length] at plain
  omega

theorem emitted (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (hit : a ∈ menu s r) (old : Tracks) (last : Bool) (rule : WindowRule) (h : Bytes) :
    let b := emit r old last a
    b.1.Valid 131072 ∧ b.1.last = last ∧ Part (Group.ctx rule) old h b.1 r.source b.2 ∧
      b.1.bytes.length = (fee r a).1 ∧ direct r a = some r.source := by
  cases a with
  | plain =>
    exact ⟨select_valid last small,select_last ..,.raw (select_plain last r.source) small,
      plain_cost ..,(Direct.Immediate.optimal wide r.source).2.2⟩
  | compressed x =>
    have ⟨valid,physical,price⟩ := admit s wide small (contains.mp hit).1 old last
    exact ⟨physical.mpr (fits small hit),rfl,valid rule h last,price,
      (s.delivered wide small (contains.mp hit).1).2.2⟩

theorem ceiling (hit : a ∈ menu s r) :
    (fee r a).1 ≤ (selectBlock true r.source).bytes.length := by
  cases a with
  | plain => exact Nat.le_refl _
  | compressed x =>
    rw [fee,Block.length]
    exact Nat.add_le_add_left (Nat.le_of_lt (contains.mp hit).2) _

end RCompress.Zstd.Joined.Stored.Wire
