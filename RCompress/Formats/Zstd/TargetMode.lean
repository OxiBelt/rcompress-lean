import RCompress.Formats.Zstd.HeaderMenu
import RCompress.Formats.Zstd.WireNeed
import RCompress.Formats.Zstd.Decoder

namespace RCompress.Zstd.Retarget

structure Goal where
  cap : Nat
  rule : Option WindowRule := none
  deriving Repr, DecidableEq

/-- No single rule requested means acceptance under both readings. -/
def Goal.requires (g : Goal) (r : WindowRule) := g.rule = none ∨ g.rule = some r

def Goal.apply (g : Goal) (p : Policy) (rule : WindowRule) : Policy :=
  { p with maxWindow := g.cap,rule }

def Goal.demand (g : Goal) (a : Need) :=
  match g.rule with
  | none => a.both
  | some r => a.floor r

theorem Goal.nonempty (g : Goal) : ∃ r, g.requires r := by
  unfold requires
  cases g.rule with
  | none => exact ⟨.rfc,.inl rfl⟩
  | some r => exact ⟨r,.inr rfl⟩

theorem Goal.exact (g : Goal) (a : Need) (w : Nat) :
    g.demand a ≤ w ↔ ∀ rule, g.requires rule → a.floor rule ≤ w := by
  unfold demand requires
  cases g.rule with
  | none =>
    simp only [true_or,forall_const,Need.both]
    exact ⟨fun e r => by cases r <;> simp only [Need.floor] <;> omega,
      fun e => Nat.max_le.mpr ⟨e .rfc,e .inclusive⟩⟩
  | some r => simp

structure Packet where
  header : Header
  blocks : List Block
  checksum : Option Nat
  deriving Repr

def Packet.frame (z : Packet) := Frame.standard z.header z.blocks z.checksum

def Packet.withHeader (z : Packet) (r : RawHeader) :=
  Frame.standard r.meaning z.blocks z.checksum

def source (p : Policy) (z : Packet) (body tr out : Bytes) :=
  BlockStream z.header.window z.blocks body ∧ Trailer z.header.checksum z.checksum tr ∧
  FrameOutput p z.frame out

def inspect (p : Policy) (g : Goal) (z : Packet) : Option Request := do
  let d ← chooseDictionary p z.header.dictionary
  let x ← Projection.scan d.tracks 0 z.blocks
  return ⟨g.demand x.need,g.cap,x.count,z.header.dictionary,z.header.checksum⟩

/-- Independent target semantics for a chosen form, fixed body
    and trailer. The raw header must be valid. The decoder ignores
    the unused bit. Require its clearance separately for emission. -/
def Supports (p : Policy) (g : Goal) (z : Packet) (body tr out : Bytes)
    (f : Form) (r : RawHeader) :=
  r.Valid ∧ r.desc.single = f.single ∧ r.meaning.content = f.content out.length ∧
  r.meaning.dictionary = z.header.dictionary ∧ r.meaning.checksum = z.header.checksum ∧
  BlockStream r.meaning.window z.blocks body ∧ Trailer r.meaning.checksum z.checksum tr ∧
  ∀ rule, g.requires rule → FrameOutput (g.apply p rule) (z.withHeader r) out

end RCompress.Zstd.Retarget
