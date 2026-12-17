import RCompress.Formats.Zlib.Preset.CandidateScan

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

structure Bucket where
  representative : Image
  others : List Image
  code : Nat
  deriving Repr, BEq

def collapse (first : Image) (others : List Image) :=
  others.foldl (fun t y => limitPair t first y) 10

@[noinline] def join (first : Image) (others : List Image) : Bucket :=
  ⟨first,others,collapse first others⟩

def prepared : List Image → Option Bucket
  | [] => none
  | a::xs => some (join a xs)

def Bucket.members (b : Bucket) := b.representative :: b.others

def compile (ds : List Bytes) (i : Nat) := prepared (select (frozen ds) i)

abbrev Index := Nat → Option Bucket
def ValidIndex (ds : List Bytes) (db : Index) :=
  ∀ i, db i = prepared (frozen (bucket ds i))

theorem index (ds : List Bytes) : ValidIndex ds (compile ds) := by
  intro i
  rw [compile,compatible ds i]

theorem count (d : Bytes) (xs : List Bytes) :
    (join (freeze d) (frozen xs)).code = (Signature.compile d xs).code := by
  have eq (a : Cache) (ys : List Bytes) :
      ((frozen ys).foldl (fun t y => limitPair t a.sample y) a.code) =
        (ys.foldl Cache.push a).code := by
    induction ys generalizing a with
    | nil => rfl
    | cons d ds ih =>
      simp only [frozen,List.map_cons,List.foldl_cons]
      exact ih (a.push d)
  exact eq (Cache.single d) xs

theorem answer (d : Bytes) (xs : List Bytes) {q : Query} (ok : q.Valid) :
    q.demand ≤ (join (freeze d) (frozen xs)).code ↔
    ∀ y ∈ d::xs, ∀ z ∈ d::xs, q.Agrees y z := by
  rw [count]
  exact Signature.correct _ _ ok

theorem contents (a : Image) (xs : List Image) : (join a xs).members = a::xs := rfl

end Catalogue

end RCompress.Zlib.Preset
