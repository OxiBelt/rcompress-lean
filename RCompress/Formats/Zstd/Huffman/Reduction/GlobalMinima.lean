import RCompress.Formats.Zstd.Huffman.Reduction.SweepMinimum

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

def merge (p : Method) (old : List Best) : List Best :=
  List.zipWith (improve p) (row p) old

def ledger (methods : List Method) : List Best :=
  methods.foldr merge (List.replicate 241 none)

theorem sizeLedger (methods : List Method) : (ledger methods).length = 241 := by
  induction methods with
  | nil => exact List.length_replicate
  | cons p ps ih =>
    change (merge p (ledger ps)).length = _
    rw [merge,List.length_zipWith,row_size,ih];rfl

theorem point (methods : List Method) (a : Pairs.Origin) :
    (ledger methods)[a.val]? = some (reduceAt methods (Pairs.weights a)) := by
  induction methods with
  | nil => exact List.getElem?_replicate_of_lt a.isLt
  | cons p ps ih =>
    change (merge p (ledger ps))[a.val]? = _
    rw [merge,List.getElem?_zipWith,atOrigin,ih]
    rfl

theorem pick {methods : List Method} {a : Pairs.Origin} {raw : Bytes}
    (valid : Rival methods (Pairs.weights a) raw) :
    ∃ p n bytes, (ledger methods)[a.val]? = some (some (p,n)) ∧
      p.send (Pairs.weights a) = some bytes ∧ WeightSpec (Pairs.weights a) bytes ∧
      bytes.length = n ∧ n ≤ raw.length := by
  obtain ⟨q,m,bidHit,le⟩ := haveBid valid
  obtain ⟨inside,cost⟩ := bid.mp bidHit
  have h := best methods (Pairs.weights a)
  rw [point]
  cases eq : reduceAt methods (Pairs.weights a) with
  | none =>
    rw [eq,Good] at h
    rw [h _ inside] at cost
    contradiction
  | some pair =>
    obtain ⟨p,n⟩ := pair
    rw [eq,Good] at h
    obtain ⟨_,sure,low⟩ := h
    rw [Method.same] at sure
    obtain ⟨bytes,hit,len⟩ := Option.map_eq_some_iff.mp sure
    exact ⟨p,n,bytes,rfl,hit,Method.valid (Method.produces hit),len,
      Nat.le_trans (low _ inside _ cost) le⟩

end RCompress.Zstd.Huffman.Reduction
