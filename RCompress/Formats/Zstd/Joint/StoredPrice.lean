import RCompress.Formats.Zstd.Joint.StoredTariff

namespace RCompress.Zstd.Joined.Stored
open LZ LZ.Wave LZ.Wave.Alphabet RCompress.Zstd.Quotient

/-- Actual two-section payload using raw or RLE literal storage,
    predefined sequence tables and only explicit offsets. -/
def body (ts : List Token) :=
  Literals.store (Group.pool ts) ++ Group.pack (Group.groups 0 ts)

def measured (ts : List Token) :=
  literalSize (Group.pool ts) + sectionSize (tally (Group.groups 0 ts))

theorem divide (n : Nat) (qs : List Sequence) :
    ((tally qs).bits + 8*n + overhead qs.length)/8 = n + sectionSize (tally qs) := by
  cases qs with
  | nil =>
    change (0+8*n+8)/8 = n+1
    omega
  | cons q qs =>
    rw [sectionSize,Quotient.count_eq,overhead,List.length_cons]
    simp only [Nat.succ_ne_zero,ite_false]
    omega

variable {ts : List Token} {v : Bytes}

theorem scaled (ok : Expands Group.limits [] ts v) :
    amount (single v) ts / 8 = measured ts := by
  have eq : single v = single (Group.pool ts) := Alphabet.mono ok
  rw [amount,measured,eq,exact_literals,← Joined.count_eq ts 0,← Joined.exact,divide]

theorem serializable (ok : Expands Group.limits [] ts v) (small : v.length ≤ 131072) :
    Group.groups 0 ts ≠ [] → Seq.standard (Group.groups 0 ts) = some (Group.pack (Group.groups 0 ts)) := by
  have run := Group.gather .rfc initial (h := []) (a := []) ok (by simpa)
  exact (Group.section_ok false none run small).2.2.2.2

theorem stored (ok : Expands Group.limits [] ts v) (small : v.length ≤ 131072) :
    measured ts = (body ts).length := by
  rw [measured,body,List.length_append,literal_eq,size_eq (serializable ok small)]

theorem exact (ok : Expands Group.limits [] ts v) (small : v.length ≤ 131072) :
    (base (single v)).cost ts / 8 = (body ts).length := by
  rw [priced,scaled ok,stored ok small]

theorem tight (ok : Expands Group.limits [] ts v) (small : v.length ≤ 131072) :
    8*(body ts).length ≤ (base (single v)).cost ts ∧
    (base (single v)).cost ts < 8*(body ts).length+8 := by
  have := exact ok small
  omega

end RCompress.Zstd.Joined.Stored
