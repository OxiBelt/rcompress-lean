import RCompress.Formats.Shared.Split
import RCompress.Cost.Evicted

namespace RCompress.Brotli.Rolling.Echo
open Wire Shared

/-- A sequence of nonfinal raw blocks. -/
def sequence (pos : Nat) (xs : Bytes) : Bits :=
  if xs = [] then []
  else
    let head := rawBlock pos (xs.take 65536)
    head ++ sequence (pos+head.length) (xs.drop 65536)
termination_by xs.length
decreasing_by
  have ne : xs ≠ [] := by assumption
  have := List.length_pos_iff.mpr ne
  rw [List.length_drop];omega

theorem atBoundary (pos : Nat) (xs : Bytes) (aligned : 0 < xs.length ∨ pos%8 = 0) :
    (pos+(sequence pos xs).length)%8 = 0 := by
  rw [sequence]
  split
  next empty => subst xs;simpa using aligned
  next more =>
    let chunk := rawBlock pos (xs.take 65536)
    have ok : (pos+chunk.length)%8 = 0 := by
      simp only [chunk,rawBlock,smallRaw,List.length_append,List.length_replicate,
        List.length_cons,List.length_nil,low_length,unpack_length,padding]
      omega
    rw [List.length_append,← Nat.add_assoc]
    exact atBoundary _ _ (.inr ok)
termination_by xs.length
decreasing_by
  have ne : xs ≠ [] := by assumption
  have := List.length_pos_iff.mpr ne
  rw [List.length_drop];omega

theorem before (e : Environment) (pos : Nat) (xs : Bytes) (h out : History) (tail : Bits)
    (endAt : Sequence e (pos+(sequence pos xs).length) (h.put xs) out tail) :
    Sequence e pos h out (sequence pos xs ++ tail) := by
  rw [sequence] at endAt ⊢
  split
  next stop =>
    subst xs
    simpa [History.put] using endAt
  next nonempty =>
    have posLen := List.length_pos_iff.mpr nonempty
    have head := raw_valid e h pos
      (by rw [List.length_take];omega : 0 < (xs.take 65536).length)
      (by rw [List.length_take];omega)
    simp only [nonempty,↓reduceIte,List.length_append,← Nat.add_assoc] at endAt
    rw [List.append_assoc]
    refine .more head (before _ _ _ _ _ _ ?_)
    rw [put_append,List.take_append_drop]
    exact endAt
termination_by xs.length
decreasing_by
  have ne : xs ≠ [] := by assumption
  have := List.length_pos_iff.mpr ne
  rw [List.length_drop];omega

def begin (w : Window) (xs : Bytes) := pack (w.wire ++ sequence w.wire.length xs)
def again (n : Nat) := pack (Split.single true n n)

theorem exact (ctx : ContextTables) (src : Sources) {w : Window} (valid : w.Valid false)
    {xs : Bytes} (lo : 2 ≤ xs.length) (hi : xs.length ≤ w.size) :
    decode ctx src false (xs.length+xs.length) (begin w xs ++ again xs.length) =
      some (xs++xs) := by
  have reg : w.large = false := by
    cases h : w.large <;> simp [Window.Valid,h] at *
  have cap : xs.length ≤ 16777200 := by
    have high : w.bits ≤ 24 := by simpa [Window.Valid,reg] using valid.2
    have := Nat.pow_le_pow_right (by decide : 0 < 2) high
    rw [Window.size] at hi;omega
  let e := environment ctx src w
  let h := History.put {} xs
  have step := Split.follow e h (by omega : 0 < xs.length) (by omega)
    (by simp [h,History.put]) hi lo (by omega)
  have finale := step.block reg true (w.wire.length+(sequence w.wire.length xs).length)
  have first := before e w.wire.length xs {} _ _ (.last finale)
  have windowHit := window_read valid []
  rw [List.append_nil] at windowHit
  have align : unpack (begin w xs) = w.wire ++ sequence w.wire.length xs := by
    rw [begin,unpack_pack,align_already]
    rw [List.length_append]
    exact atBoundary _ _ (.inl (by omega))
  have eq : LZ.periodic xs xs.length xs.length = xs := by
    simpa using Eviction.onePass xs []
  have lit : (Split.grow h xs.length xs.length).bytes.toList = xs++xs := by
    simp [Split.grow,h,History.put,eq]
  refine decode_iff.mpr ⟨by simp,_,_,_,_,accept_of_run windowHit,first,lit.symm,?_⟩
  rw [again,← pack_append,align,List.append_assoc,unpack_pack]

end RCompress.Brotli.Rolling.Echo
