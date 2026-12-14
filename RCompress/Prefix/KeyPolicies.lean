import RCompress.Prefix.KeyRouting

namespace RCompress.PrefixCode.Threshold.Mixed
open Wire Slice Enumerate

/-- Assign the maximum number of short words via the lexicographic
    order, using the same full table as the fixed-width ranker. -/
def lex (f : Oracle) (xs : List Nat) := Reserve.emit 4 short (save f 0 254 xs)

def lexRead (f : Oracle) (data : Bytes) : Option (List Nat × Bytes) := do
  let (i,tail) ← Reserve.read 4 short data
  if i < classes then return (extract f 0 1 254 i 10,tail)
  else none

variable {f : Oracle} {p : Plan} {xs : List Nat} {data tail : Bytes}

theorem lex_exact (ok : Correct 254 f) (s : Signature) : lex f s.val = maximal s := by
  have live : Reach 0 (254-254) (2*1) := .root (by decide)
  rw [lex,save_eq ok s.property (by decide) live (by decide)]
  rfl

theorem lex_iff (ok : Correct 254 f) :
    lexRead f data = some (xs,tail) ↔ Legal 10 1 254 xs ∧ data = lex f xs ++ tail := by
  constructor
  · intro run
    obtain ⟨⟨i,rest⟩,start,last⟩ := Option.bind_eq_some_iff.mp run
    dsimp only at last
    split at last
    next lt =>
      cases last
      obtain ⟨valid,eq⟩ := pulled ok (n := i) (by rw [Series.cardinal]; exact lt)
      exact ⟨valid,by rw [lex,eq]; exact ((Reserve.exact full_space.1).mp start).2⟩
    next => cases last
  · rintro ⟨valid,rfl⟩
    obtain ⟨lt,inv⟩ := saved ok valid
    rw [Series.cardinal] at lt
    change save f 0 254 xs < classes at lt
    have room := Nat.lt_of_lt_of_le lt full_space.2
    simp [lexRead,lex,Reserve.recover full_space.1 room,lt,inv]

theorem active_guarantee (ready : Ready p) :
    Reserve.TwoLengths 4 (fun x : Signature => put p x.val) ∧
    Reserve.Separate (fun x : Signature => put p x.val) ∧
    ∀ x : Signature, (put p x.val).length = 4 ↔ x.val.sum ≤ 135 := by
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [(rank_exact ready x.property).2.2]
    split <;> simp
  · intro x y a b eq
    have hit := (read_iff ready (tail := a) (data := put p x.val ++ a)).mpr ⟨x.property,rfl⟩
    rw [eq] at hit
    have good := (read_iff ready (tail := b) (data := put p y.val ++ b)).mpr ⟨y.property,rfl⟩
    exact Subtype.ext (Prod.mk.inj (Option.some.inj (hit.symm.trans good))).1
  · intro x
    rw [(rank_exact ready x.property).2.2]
    split <;> simp_all

end RCompress.PrefixCode.Threshold.Mixed
