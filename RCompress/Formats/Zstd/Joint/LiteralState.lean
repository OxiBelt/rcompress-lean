import RCompress.Algorithms.Waves.LiteralSupport
import RCompress.Formats.Zstd.Sizing

namespace RCompress.Zstd.Joined.Stored
open LZ LZ.Wave.Alphabet RCompress.Zstd.Quotient

/-- Floor changes in the literal header stop after the second threshold. -/
def bucket (n : Nat) := min 4096 n

def payload (mono : Bool) (n : Nat) := if mono then 0 else n

def header (mono : Bool) (n : Nat) :=
  literalHeader n + if mono then min 1 n else 0

def literalPrice (mono : Bool) (n : Nat) := payload mono n + header mono (bucket n)

theorem step (n : Nat) : bucket (bucket n + 1) = bucket (n+1) := by
  unfold bucket;omega

theorem terminal (n : Nat) (u : Bool) : header u (bucket n) = header u n := by
  by_cases small : n ≤ 4096
  · rw [bucket,Nat.min_eq_right small]
  have big : ¬n < 4096 := by omega
  have later : ¬n < 32 := by omega
  simp [header,literalHeader,bucket,Nat.min_eq_left (show 4096 ≤ n by omega),
    big,later,Nat.min_eq_left (show 1 ≤ n by omega)]

theorem exact_literals (xs : Bytes) :
    literalPrice (single xs) xs.length = literalSize xs := by
  rw [literalPrice,terminal]
  change payload (single xs) xs.length + header (single xs) xs.length =
    literalHeader xs.length + (if 1 < xs.length ∧ single xs then 1 else xs.length)
  cases single xs
  · simp [header,payload,Nat.add_comm]
  · by_cases many : 1 < xs.length
    · simp [header,payload,many,Nat.min_eq_left (Nat.le_of_lt many)]
    · simp [header,payload,many,Nat.min_eq_right (Nat.le_of_not_gt many)]

variable {ts : List Token} {p : Limits} {v : Bytes}

theorem closed (ok : Expands p [] ts v) :
    literalPrice (single v) (Group.pool ts).length = (Literals.store (Group.pool ts)).length := by
  have same : single v = single (Group.pool ts) := mono ok
  rw [same,exact_literals,literal_eq]

theorem spill (u : Bool) (n : Nat) :
    payload u (n+1) = payload u 1 + payload u n := by
  unfold payload;split <;> omega

theorem cap (n : Nat) : bucket n ≤ 4096 := Nat.min_le_left _ _

theorem seeded_gap :
    let p := Group.pool seeded
    literalPrice false p.length = 3 ∧ (Literals.store p).length = 2 := by
  decide +kernel

end RCompress.Zstd.Joined.Stored
