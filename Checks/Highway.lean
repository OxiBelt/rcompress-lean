import Checks.Common

namespace Checks
open RCompress Highway

/-- Selected published 256-bit known answers, little-endian lane order.
    The external HashVectors reader checks all 65 without storing the
    upstream implementation. Source and digest in Research/Highway.md. -/
def fixedAnswers : List (Nat × Lanes) := [
  (0,⟨0xdd44482ac2c874f5,0xd946017313c7351f,0xb3aebeccb98714ff,0x41da233145751df4⟩),
  (1,⟨0xedb941bce45f8254,0xe20d44ef3dcac60f,0x72651b9bcb324a47,0x2073624cb275e484⟩),
  (31,⟨0x6880e276601a644d,0xb3728b20b10fb7da,0xd0bd12060610d16e,0x8aef14ef33452ef2⟩),
  (32,⟨0xbce38c9039a1c3fe,0x42d56326a3c11289,0xe35595f764fcaea9,0xc9b03c6bc9475a99⟩),
  (64,⟨0x90d8e6ff6ac12475,0x1a422a196edac1f2,0x9e3765fe1f8eb002,0xc1bdd7c4c351cfbe⟩)]

def highway : IO Unit := do
  let seq := (List.range 257).map UInt8.ofNat
  let key := packet (seq.take 32)
  for (n,ans) in fixedAnswers do
    verify "published hash lanes" (digest key (seq.take n) == bytes ans)
    verify "scheduled hash lanes" (Ahead.digest key (seq.take n) == bytes ans)
  let mut runs := 0
  for n in List.range 65 ++ [95,96,97,127,128,257] do
    let msg := seq.take n
    let plain := feed (start key) msg
    let early := Ahead.feed (Ahead.start key) msg
    verify "hash state" (early.committed == plain && early.pending.isSome == decide (n%32 ≥ 16))
    verify "half-step count" (Ahead.charged (Ahead.start key) msg == n/16)
    for i in [:n+1] do
      let left := msg.take i
      let right := msg.drop i
      verify "packet split" (feed (feed (start key) left) right == plain)
      verify "pipelined split" (Ahead.feed (Ahead.feed (Ahead.start key) left) right == early)
      runs := runs + 1
  let tail := seq.take 16
  let early := lower (init key).left (readPair tail)
  let wrong := combine early (init key).right
  verify "discard partial prediction" (digest key tail != finalize wrong tail)
  let out := digest key seq
  verify "checksum" (Container.matchesHash (some key) (some out) seq)
  verify "missing key" (!Container.matchesHash none (some out) seq)
  verify "wrong key" (!Container.matchesHash (some first) (some out) seq)
  verify "missing value" ((Container.fetch (some key) (fun _ => none) out).isNone)
  verify "hash resolver" (Container.fetch (some key) (fun _ => some seq) out == some seq)
  verify "wrong dictionary" ((Container.fetch (some key) (fun _ => some []) out).isNone)
  for n in [:1025] do
    for w in [0,1,4,16] do
      for slack in [0,1,2,4,16,32] do
        let base := Ahead.waitCost n w
        let ahead := Ahead.speculativeCost n w slack
        let saving := (n/32)*min w slack
        let waste := if n%32 < 16 then 0 else w
        verify "schedule tradeoff" (ahead + saving == base + waste)
  IO.println s!"HighwayHash-256 known answers, {runs} streaming splits and scheduling thresholds passed"

end Checks
