import RCompress.Checksum.Highway.Finalize
import RCompress.Core.Packets

namespace RCompress.Highway

abbrev Stream := Packets.Cursor State

def absorb (s : State) (xs : Bytes) := update s (packet xs)

def start (key : Lanes) : Stream := ⟨init key,[]⟩

def feed := Packets.feed 32 absorb (by decide)

def result (s : Stream) := finalize s.state s.tail

def digest (key : Lanes) (xs : Bytes) := result (feed (start key) xs)

def Digest (key : Lanes) (xs out : Bytes) :=
  ∃ finalState, Packets.Groups 32 absorb (init key) xs finalState ∧
    out = bytes (finish (partialPacket finalState.state finalState.tail))

theorem feed_append (s : Stream) (xs ys : Bytes) :
    feed s (xs ++ ys) = feed (feed s xs) ys := Packets.feed_append ..

theorem normal (key : Lanes) (xs : Bytes) :
    Packets.Groups 32 absorb (init key) xs (feed (start key) xs) :=
  Packets.consume_spec ..

theorem tail_bound (s : Stream) (xs : Bytes) :
    (feed s xs).tail.length ≤ 31 := by
  have h := Packets.bound 32 absorb (by decide) s.state (s.tail ++ xs)
  exact Nat.le_of_lt_succ h

theorem digest_iff {key : Lanes} {xs out : Bytes} : digest key xs = out ↔ Digest key xs out := by
  constructor
  · rintro rfl
    exact ⟨_,normal key xs,rfl⟩
  · rintro ⟨s,h,rfl⟩
    have eq : feed (start key) xs = s := h.result (by decide)
    rw [digest,eq]
    rfl

theorem digest_width (key : Lanes) (xs : Bytes) : (digest key xs).length = 32 :=
  output_size ..

end RCompress.Highway
