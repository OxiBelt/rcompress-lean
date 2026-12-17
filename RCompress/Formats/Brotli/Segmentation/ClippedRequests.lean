import RCompress.Formats.Brotli.Segmentation.InvisibleDifference

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

/-- At positions 1 and 2, clip widths that ask for the same
    remaining suffix inside the tile. Position 3 needs no digit. -/
def second (x : Nat) := if x = 4 then 3 else min x 2
def third (x : Nat) := if x = 0 then 0 else if x = 4 then 2 else 1
def address (c : Nat) := c%5 + 5*second (c/5%5) + 20*third (c/25%5)

def source (key : Nat) :=
  let b := key/5%4
  let c := key/20%3
  key%5 + 5*(if b = 3 then 4 else b) + 25*(if c = 2 then 4 else c)

theorem low (c : Nat) : address c < 60 := by
  unfold address second third
  repeat' first | split | omega

theorem address_eq (c : Nat) : address (c%125) = address c := by
  unfold address
  rw [show c%125%5 = c%5 by omega,show (c%125)/5%5 = c/5%5 by omega,
    show (c%125)/25%5 = c/25%5 by omega]

theorem codeFirst (c : Nat) : (sample c).take 3 = (sample (c%125)).take 3 := by
  change [byte (digit 5 c 0),byte (digit 5 c 1),byte (digit 5 c 2)] =
    [byte (digit 5 (c%125) 0),byte (digit 5 (c%125) 1),byte (digit 5 (c%125) 2)]
  have eq (i : Nat) (lo : i < 3) : digit 5 c i = digit 5 (c%125) i := by
    have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases e with rfl|rfl|rfl <;> unfold digit <;> omega
  rw [eq 0 (by decide),eq 1 (by decide),eq 2 (by decide)]

theorem lastFree {xs ys : Bytes} (a : xs.length = 4) (b : ys.length = 4)
    (same : xs.take 3 = ys.take 3) (op : Rewrite) (q : Nat) :
    flags op q xs = flags op q ys := by
  have l (z : Bytes) (e : z.length = 4) :
      flags op q z = flags op q (z.take 3) ++ [decide (ending op q (z.take 3) = 0)] := by
    have len : (z.drop 3).length = 1 := by rw [List.length_drop,e]
    obtain ⟨x,h⟩ := List.length_eq_one_iff.mp len
    have law := Lane.splitAt op q (z.take 3) (z.drop 3)
    rw [List.take_append_drop,h] at law
    exact law
  rw [l xs a,l ys b,same]

theorem endFree (c : Nat) : masks (sample c) = masks (sample (c%125)) := by
  have h (op : Rewrite) : sector op (sample c) = sector op (sample (c%125)) :=
    Segment.same fun q _ => congrArg row (lastFree (size c) (size _) (codeFirst c) op q)
  rw [masks,masks,h,h]

end Tile

end RCompress.Brotli.Segment
