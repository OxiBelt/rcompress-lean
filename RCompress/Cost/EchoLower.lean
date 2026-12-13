import RCompress.Formats.Brotli.EchoWire
import RCompress.Pipeline.RollingPreview

namespace RCompress.Brotli.Rolling.Echo
open Wire

variable {w : Window} {ctx : ContextTables} {src : Sources} {n : Nat}

/-- After an n-byte output cut, past input and past output are
    inaccessible except through the checkpoint. -/
def Continues (ctx : ContextTables) (src : Sources) (w : Window) (n : Nat)
    (save : Bytes → Nat) (resume : Nat → Bytes → Option Bytes) :=
  ∀ h : Bytes, h.length = n → ∀ tail out,
    decode ctx src false (n+n) (begin w h ++ tail) = some out →
    resume (save (begin w h)) tail = some (out.drop n)

theorem recover (valid : w.Valid false) (lo : 2 ≤ n) (hi : n ≤ w.size)
    {save : Bytes → Nat} {resume : Nat → Bytes → Option Bytes}
    (ok : Continues ctx src w n save resume) (x : Bytes) (eq : x.length = n) :
    resume (save (begin w x)) (again n) = some x := by
  subst n
  simpa using ok x rfl _ _ (exact ctx src valid lo hi)

theorem minimum (valid : w.Valid false) (lo : 2 ≤ n) (hi : n ≤ w.size)
    {save : Bytes → Nat} {resume : Nat → Bytes → Option Bytes}
    (ok : Continues ctx src w n save resume) (states : Nat)
    (bound : ∀ h : Bytes, h.length = n → save (begin w h) < states) :
    2^(8*n) ≤ states := by
  let f := fun i : BitVec (8*n) => begin w (little n i.toNat)
  apply (Numbering.word (8*n)).minimum (fun i => save (f i)) _ states
    (fun _ => bound _ (little_length ..))
  intro a b same
  have one : resume (save (f a)) (again n) = some (little n a.toNat) :=
    recover valid lo hi ok _ (little_length ..)
  have two : resume (save (f b)) (again n) = some (little n b.toNat) :=
    recover valid lo hi ok _ (little_length ..)
  rw [same,two] at one
  have eq := congrArg (fun z => value (unpack z)) (Option.some.inj one)
  simp only [unpack_little,value_low a.isLt,value_low b.isLt] at eq
  exact BitVec.eq_of_toNat_eq eq.symm

theorem bits (valid : w.Valid false) (lo : 2 ≤ n) (hi : n ≤ w.size)
    {save : Bytes → Nat} {resume : Nat → Bytes → Option Bytes}
    (ok : Continues ctx src w n save resume) (count : Nat)
    (bound : ∀ h : Bytes, h.length = n → save (begin w h) < 2^count) : 8*n ≤ count := by
  have lower := minimum valid lo hi ok _ bound
  exact Nat.le_of_not_gt (fun lt => Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) lt) lower)

theorem rolling (ctx : ContextTables) (src : Sources) (valid : w.Valid false)
    {xs : Bytes} (lo : 2 ≤ xs.length) (hi : xs.length ≤ w.size) :
    (drainAll ctx src false (xs.length+xs.length) [begin w xs,again xs.length]).final =
      some (xs++xs) := by
  rw [Rolling.exact,Resume.decode_eq]
  simpa using exact ctx src valid lo hi

end RCompress.Brotli.Rolling.Echo
