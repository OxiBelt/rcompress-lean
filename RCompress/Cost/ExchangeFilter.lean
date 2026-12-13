import RCompress.Algorithms.ExchangeSet

namespace RCompress.Zstd.Huffman.Exchange
open PrefixCode Literals

def headerSize (b : Book) := 1 + Dyadic.budget (Training.spell b.widths b.depth)

theorem previewTree {b : Book}
    (ok : Complete (Training.spell b.widths b.depth) b.widths b.depth) :
    (Training.emit b).length = headerSize b :=
  (Dyadic.send_spec ok).2.1

namespace Trial

variable {b : Book} {xs : Bytes}

def altered (t : Trial b) := update b t.ok

def estimate (n : Nat) (o : Summary) (t : Trial b) :=
  fee n + (headerSize t.altered + o.price t.i t.j)

def baseFee (b : Book) (n : Nat) := fee n + headerSize b

def filter (n best : Nat) (o : Summary) : Trial b → Bool :=
  let threshold := baseFee b n
  fun t => decide (threshold + o.price t.i t.j < best + 3)

def finalists (b : Book) (n best : Nat) (o : Summary) :=
  (survivors b o).filter (filter n best o)

theorem cap (b : Book) (n best : Nat) (o : Summary) :
    (finalists b n best o).length ≤ 30 :=
  Nat.le_trans (List.length_filter_le ..) (work ..)

theorem dominance (le : b.depth ≤ 11) (o : Summary) (n : Nat) (x : Trial b) :
    ∃ y ∈ survivors b o, y.estimate n o ≤ x.estimate n o := by
  obtain ⟨y,mem,eq,cheaper⟩ :=
    Buckets.covers (policy b o) (present x) (by rw [policy_key];exact range le x)
  rw [policy_key] at eq
  obtain ⟨last,sameLeft⟩ := same le (x := y) (y := x) eq
  have sizes : headerSize y.altered = headerSize x.altered := by
    exact congrArg (1+·) (y.ok.group x.ok sameLeft (by rw [last]) b.depth)
  exact ⟨y,mem,by rw [estimate,estimate,sizes];exact Nat.add_le_add_left (Nat.add_le_add_left cheaper _) _⟩

theorem eligible (allowed : Complete (Training.spell b.widths b.depth) b.widths b.depth)
    (n best : Nat) (o : Summary) (x : Trial b) (wins : x.estimate n o < best) :
    filter n best o x = true := by
  have lower : headerSize b ≤ headerSize x.altered + 3 :=
    Nat.add_le_add_left (x.ok.limit allowed.2.1 (Dyadic.mass_limit allowed).1) 1
  rw [filter,decide_eq_true_eq,baseFee]
  unfold estimate at wins
  omega

theorem represents (allowed : Complete (Training.spell b.widths b.depth) b.widths b.depth)
    (n best : Nat) (o : Summary) (x : Trial b) (wins : x.estimate n o < best) :
    ∃ y ∈ finalists b n best o, y.estimate n o ≤ x.estimate n o := by
  obtain ⟨y,mem,le⟩ := dominance allowed.2.1 o n x
  exact ⟨_,List.mem_filter.mpr ⟨mem,eligible allowed _ _ _ _ (Nat.lt_of_le_of_lt le wins)⟩,le⟩

theorem price (many : Training.varied xs) (x : Trial (Training.book xs)) :
    x.estimate xs.length (summarize (Training.book xs) xs) =
      quote x.altered (Training.emit x.altered).length xs := by
  have eq : (Training.emit x.altered).length = headerSize x.altered :=
    previewTree (complete many x.ok)
  rw [estimate,quote,eq,reprice x.ok (Training.support xs)]
  rfl

end Trial
end RCompress.Zstd.Huffman.Exchange
