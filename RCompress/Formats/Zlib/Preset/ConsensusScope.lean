import RCompress.Formats.Zlib.Preset.CachedAgreement

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Signature

structure Cache where
  sample : Image
  code : Nat
  deriving Repr, BEq

def cache (a : Group) := Cache.mk (freeze a.representative) a.code

def Cache.single (d : Bytes) : Cache := ⟨freeze d,10⟩
def Cache.push (a : Cache) (d : Bytes) : Cache :=
  ⟨a.sample,limitPair a.code a.sample (freeze d)⟩

@[noinline] def compile (d : Bytes) (xs : List Bytes) := xs.foldl Cache.push (Cache.single d)

theorem append {a : Group} (lo : a.code < 11) (x : Bytes) :
    (cache a).push x = cache (a.merge (Group.single x)) := by
  simp only [Cache.push,cache,equivalent lo,Group.merge,Group.single,
    Nat.min_eq_left (show a.code ≤ 10 by omega)]

theorem fold {a : Group} (lo : a.code < 11) (xs : List Bytes) :
    xs.foldl Cache.push (cache a) =
      cache (xs.foldl (fun g d => g.merge (Group.single d)) a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,List.foldl_cons,append lo]
    apply ih
    simp only [Group.merge]
    omega

theorem compiled (d : Bytes) (xs : List Bytes) : compile d xs = cache (Group.scan d xs) :=
  fold (a := Group.single d) (by change 10 < 11;decide) xs

theorem validCode (d : Bytes) (xs : List Bytes) : (compile d xs).code < 11 := by
  rw [compiled]
  exact Group.noLoss (Group.scanExact ..)

theorem correct (d : Bytes) (xs : List Bytes) {q : Query} (ok : q.Valid) :
    q.demand ≤ (compile d xs).code ↔ ∀ y ∈ d::xs, ∀ z ∈ d::xs, q.Agrees y z := by
  rw [compiled]
  exact Group.reflects d xs ok

theorem original (d : Bytes) (xs : List Bytes) : (compile d xs).sample = freeze d := by
  unfold compile
  have h (x : Cache) (ys : List Bytes) : (ys.foldl Cache.push x).sample = x.sample := by
    induction ys generalizing x with
    | nil => rfl
    | cons d ds ih => rw [List.foldl_cons,ih];rfl
  rw [h];rfl

end Signature

end RCompress.Zlib.Preset
