import RCompress.Formats.Brotli.Segmentation.StateMinimum

namespace RCompress.Brotli.Segment

def summary (op : Rewrite) (xs : Bytes) := table (width op) (trace op xs)

def ending (op : Rewrite) (q : Nat) (xs : Bytes) := run q (trace op xs)

theorem combine (op : Rewrite) (xs ys : Bytes) :
    summary op (xs++ys) = merge (width op) (summary op xs) (summary op ys) := by
  rw [summary,summary,summary,merge_eq (valid op xs) (valid op ys),trace,List.map_append];rfl

theorem endState {op : Rewrite} {q : Nat} (lt : q < width op) (xs : Bytes) :
    digit (width op) (summary op xs) q = ending op q xs := look (valid op xs) lt

theorem classify (op : Rewrite) (n c : Nat) :
    c ∈ states (width op) n ↔ ∃ xs, xs.length = n ∧ summary op xs = c := by
  rw [statesExact]
  constructor
  · rintro ⟨us,good,eq,rfl⟩
    exact ⟨us.map leader,by rw [List.length_map,eq],by rw [summary,instantiate op good]⟩
  · rintro ⟨xs,rfl,rfl⟩
    exact ⟨trace op xs,valid op xs,List.length_map ..,rfl⟩

theorem possible (op : Rewrite) (c : Nat) :
    c ∈ algebra (width op) ↔ ∃ xs, summary op xs = c := by
  rw [← range]
  simp only [← statesExact,classify]
  constructor
  · rintro ⟨_,xs,_,h⟩;exact ⟨_,h⟩
  · rintro ⟨xs,rfl⟩;exact ⟨_,xs,rfl,rfl⟩

def bits : Rewrite → Nat
  | .shift _ => 8
  | .ferment => 5

theorem ceiling (op : Rewrite) : width op ^ width op ≤ 2^bits op := by
  cases op with
  | ferment => decide
  | shift _ => change 4^4 ≤ 2^8;decide

theorem limitBits (op : Rewrite) (xs : Bytes) : summary op xs < 2^bits op :=
  Nat.lt_of_lt_of_le (validTable (valid op xs)) (ceiling op)

def record (op : Rewrite) (xs : Bytes) : Fin (2^bits op) := ⟨_,limitBits op xs⟩

theorem readRecord (op : Rewrite) (xs : Bytes) (q : Nat) (lo : q < width op) :
    digit (width op) (record op xs).val q = ending op q xs := endState lo xs

theorem sameEncoding (op : Rewrite) (xs ys : Bytes) :
    record op xs = record op ys ↔ ∀ i < width op, ending op i xs = ending op i ys := by
  rw [Fin.ext_iff]
  exact sameTable (valid op xs) (valid op ys)

end RCompress.Brotli.Segment
