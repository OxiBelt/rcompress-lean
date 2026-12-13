import RCompress.Algorithms.LiteralOffer

namespace RCompress.Zstd.Literals
open Huffman

def freshTree (xs : Bytes) : Proposal :=
  let b := Training.book xs
  ⟨b,some (Training.emit b)⟩

def carry (old : Option Book) (xs : Bytes) : Offer :=
  let base := storage old xs
  match old with
  | none => base
  | some b =>
    if b.depth ≤ 11 then (Proposal.mk b none).improve xs base else base

/-- Break size ties by retaining the old tree and prefer storage to
    repeated use. Even a useful new tree must pay its own description. -/
def adaptive (old : Option Book) (xs : Bytes) : Offer :=
  let base := carry old xs
  if Training.varied xs then (freshTree xs).improve xs base else base

variable {xs : Bytes} {old : Option Book} {b : Book}

theorem storage_ok (cap : xs.length ≤ 131072) (old : Option Book) :
    (storage old xs).Valid old xs := ⟨store_spec old cap,rfl,Nat.le_refl _⟩

theorem carry_ok (cap : xs.length ≤ 131072) (old : Option Book) :
    (carry old xs).Valid old xs := by
  cases old with
  | none => exact storage_ok cap _
  | some b =>
    simp only [carry]
    split
    next ok => exact Proposal.improve_ok ⟨rfl,ok⟩ (storage_ok cap _) cap
    next => exact storage_ok cap _

theorem adaptive_ok (cap : xs.length ≤ 131072) (old : Option Book) :
    (adaptive old xs).Valid old xs := by
  unfold adaptive
  split
  next yes => exact Proposal.improve_ok (Training.encoded yes).1 (carry_ok cap _) cap
  next => exact carry_ok cap _

theorem no_regress (old : Option Book) (xs : Bytes) :
    (adaptive old xs).size ≤ (carry old xs).size := by
  rw [adaptive]
  split
  · exact Proposal.monotone ..
  · exact Nat.le_refl _

theorem reuse_price (depth : b.depth ≤ 11) (live : Supported b.alphabet xs) :
    (carry (some b) xs).size = min (store xs).length (quote b 0 xs) := by
  simp only [carry,depth,↓reduceIte]
  exact Proposal.exact _ _ _ live

theorem fresh_price (old : Option Book) (many : Training.varied xs) :
    (adaptive old xs).size = min (carry old xs).size
      (quote (Training.book xs) (Training.emit (Training.book xs)).length xs) := by
  simp only [adaptive,many,↓reduceIte]
  exact Proposal.exact _ _ _ (Training.support _)

theorem reused (depth : b.depth ≤ 11) (live : Supported b.alphabet xs) {four : Bool}
    (legal : Encodable xs.length (packStreams b four xs).length four) :
    (adaptive (some b) xs).size ≤ (reuse b four xs).length := by
  apply Nat.le_trans (no_regress ..)
  simp only [carry,depth,↓reduceIte]
  exact Proposal.wins live (by
    rw [show (Proposal.mk b none).tree = 0 from rfl,Nat.zero_add];exact legal)

theorem learned (old : Option Book) (many : Training.varied xs) {four : Bool}
    (legal : Encodable xs.length (Training.emit (Training.book xs) ++
      packStreams (Training.book xs) four xs).length four) :
    (adaptive old xs).size ≤
      (fresh (Training.book xs) (Training.emit (Training.book xs)) four xs).length := by
  simp only [adaptive,many,↓reduceIte]
  rw [List.length_append] at legal
  exact Proposal.wins (Training.support _) legal

end RCompress.Zstd.Literals
