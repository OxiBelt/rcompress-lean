import RCompress.Formats.Zstd.Reverse.ChoiceTally
import RCompress.Formats.Zstd.Joint.StoredPrice

namespace RCompress.Zstd.Backward
open LZ LZ.Wave RCompress.Zstd.Quotient
open RCompress.Zstd.Joined.Stored (literalPrice overhead)

def price (u : Bool) (xs : List Tagged) :=
  (finish 0 xs).bits + 8*literalPrice u (Group.pool (tokens xs)).length +
    overhead (Joined.count (tokens xs))

def body (xs : List Tagged) :=
  Literals.store (Group.pool (tokens xs)) ++ Group.pack (commands 0 xs)

variable {xs : List Tagged} {v : Bytes} {r t : Repeats}

theorem count (xs : List Tagged) (p : Nat) :
    (commands p xs).length = Joined.count (tokens xs) :=
  (shift p xs).2.trans (Joined.count_eq ..)

theorem stored (ok : Expands Group.limits [] (tokens xs) v)
    (live : Runs r 0 xs t) (small : v.length ≤ 131072) :
    price (Wave.Alphabet.single v) xs / 8 = (body xs).length := by
  have run := projection ok live .rfc [] small
  have generated : commands 0 xs ≠ [] → Seq.standard (commands 0 xs) = some (Group.pack (commands 0 xs)) :=
    (Group.section_ok false none run small).2.2.2.2
  have same : Wave.Alphabet.single v = Wave.Alphabet.single (Group.pool (tokens xs)) :=
    Wave.Alphabet.mono ok
  rw [price,body,List.length_append,same,Joined.Stored.exact_literals,← count xs 0,
    ← agrees,Joined.Stored.divide,literal_eq,size_eq generated]

theorem ready (ok : Expands Group.limits [] (tokens xs) v)
    (live : Runs r 0 xs t) (small : v.length ≤ 131072) (old : Tracks) :
    let qs := commands 0 xs
    Group.Offer.Sound ⟨body xs,⟨t,old.tree,Group.tables old.tables qs⟩⟩
      {old with repeats := r} v := by
  intro qs rule h last
  have direct := projection ok live rule h small
  have lit : (Group.pool (tokens xs)).length ≤ 131072 := by
    have := Group.count direct
    omega
  have wire := (Group.section_ok false old.tables direct small).2.2.1
  exact .coded rfl rfl (Literals.store_spec old.tree lit) wire direct small

end RCompress.Zstd.Backward
