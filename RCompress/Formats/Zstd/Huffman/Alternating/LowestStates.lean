

import RCompress.Formats.Zstd.Huffman.DualEncode
import RCompress.Cost.FSEGap

namespace RCompress.Zstd.Huffman.Alternating
open Wire FSE

variable {t : Table} {i j a b : Nat} {s r : Cell} {bs cs : Bits} {ws : List Nat}

theorem least (head : (t.source s.symbol)[0]? = some i)
    (other : t.cells[a]? = some s) : penalty i a = 0 := by
  have mem := Table.source_mem (sym := s.symbol) (b := s.interval) other
  obtain ⟨k,hit⟩ := List.mem_iff_getElem?.mp mem
  rw [Table.ordered head hit,penalty,ite_eq_right (by omega)]

theorem lastTwo (first : t.cells[a]? = some s) (second : t.cells[b]? = some r)
    (got : encodeDual t [s.symbol,r.symbol] = some (i,j,bs)) :
    bs = [] ∧ penalty i a = 0 ∧ penalty j b = 0 := by
  rw [encodeDual,finalPair] at got
  obtain ⟨_,h,tail⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨_,k,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
  split at eq
  · cases eq
    exact ⟨rfl,least h first,least k second⟩
  · contradiction

theorem length (ok : Dual t i j cs ws) : 2 ≤ ws.length := by
  induction ok with
  | final => simp
  | next _ _ ih => simp;omega

theorem unwind {x : Nat} (big : 2 ≤ ws.length)
    (got : encodeDual t (x::ws) = some (i,j,bs)) :
    ∃ k tail code, encodeDual t ws = some (j,k,tail) ∧
      t.Edge i x k code ∧ bs = code++tail := by
  rcases ws with _|⟨_,(_|⟨_,_⟩)⟩
  · contradiction
  · contradiction
  rw [encodeDual] at got
  obtain ⟨⟨_,_,_⟩,p,h⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨⟨_,_⟩,q,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  exact ⟨_,_,_,p,Table.linear_sound q,rfl⟩

end RCompress.Zstd.Huffman.Alternating
