import RCompress.Core.ByteReserve

namespace RCompress.Wire.Reserve

def room (w s : Nat) := s + 256 * (2^(8*w) - s)

def emit (w s n : Nat) :=
  if n < s then little w n
  else little w (s+(n-s)/256) ++ little 1 ((n-s)%256)

def read (w s : Nat) (xs : Bytes) : Option (Nat × Bytes) := do
  let (h,tail) ← readLittle w xs
  if h < s then some (h,tail) else
    let (lo,rest) ← readLittle 1 tail
    return (s + 256*(h-s)+lo,rest)

variable {w s n : Nat}

theorem lengths (w s n : Nat) :
    (emit w s n).length = if n < s then w else w+1 := by
  unfold emit
  split <;> simp

theorem recover (fits : s ≤ 2^(8*w)) (ok : n < room w s) (tail : Bytes) :
    read w s (emit w s n ++ tail) = some (n,tail) := by
  rw [emit]
  split
  next short => simp [read,readLittle_emit (Nat.lt_of_lt_of_le short fits),short]
  next long =>
    unfold room at ok
    have high : s+(n-s)/256 < 2^(8*w) := by omega
    have low : (n-s)%256 < 2^(8*1) := by omega
    have ge : ¬s+(n-s)/256 < s := by omega
    have eq : s + 256*((s+(n-s)/256)-s)+(n-s)%256 = n := by omega
    simp only [read,List.append_assoc,readLittle_emit high,Option.bind_eq_bind,Option.bind_some,
      ge,↓reduceIte,readLittle_emit low,eq,Option.pure_def]

theorem exact {xs rest : Bytes} (fits : s ≤ 2^(8*w)) :
    read w s xs = some (n,rest) ↔ n < room w s ∧ xs = emit w s n ++ rest := by
  refine ⟨?_,fun ⟨ok,eq⟩ => eq.symm ▸ recover fits ok rest⟩
  intro run
  obtain ⟨⟨h,tail⟩,first,more⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨hi,rfl⟩ := readLittle_iff.mp first
  dsimp only at more
  split at more
  next small =>
    cases more
    rw [emit,ite_eq_left small]
    exact ⟨by unfold room; omega,rfl⟩
  next large =>
    obtain ⟨⟨lo,_⟩,next,done⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨lt,rfl⟩ := readLittle_iff.mp next
    cases done
    rw [emit,ite_eq_right (by omega : ¬s+256*(h-s)+lo < s)]
    rw [show s+(s+256*(h-s)+lo-s)/256 = h by omega,
      show (s+256*(h-s)+lo-s)%256 = lo by omega,List.append_assoc]
    exact ⟨by unfold room; omega,rfl⟩

end RCompress.Wire.Reserve
