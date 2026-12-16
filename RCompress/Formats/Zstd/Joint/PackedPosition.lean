import RCompress.Formats.Zstd.Joint.DenseCode
import RCompress.Formats.Zstd.Joint.LayoutCatalog
import RCompress.Formats.Zstd.Joint.AddressOptimum

namespace RCompress.Zstd.Joined.Stored.Compact.Layout
open LZ

def index (w : Nat) (z : Position) := placeRank w (locate w z)

def encode (w : Nat) (z : Position) := BitVec.ofNat 40 (index w z)

def scalar (w d : Nat) (data : Array Nat) (i : Nat) (b : BitVec 40) :=
  rebuild w i (recover w d data b.toNat)

def parallel (w : Nat) (ws : List Nat) (data : Array Nat) (i : Nat) (b : BitVec 40) :=
  let g := SIMD.run (probe data b.toNat) 0 ws
  rebuild w i (fetch w data b.toNat g)

variable {w i d : Nat} {u : Bool} {x y : Position} {ws : List Nat}

theorem fits (positive : 0 < w) (small : w ≤ 134) (ok : Possible u x) : index w x < 2^40 :=
  Nat.lt_of_lt_of_le (bounded (range positive ok)) ((cutoff positive).2.mpr small)

theorem clean (positive : 0 < w) (small : w ≤ 134) (ok : Possible u x) :
    (encode w x).toNat = index w x := by
  rw [encode,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (fits positive small ok)]

theorem compare {v : Bool} (positive : 0 < w) (small : w ≤ 134)
    (left : Possible u x) (right : Possible v y) (same : x.prior = y.prior) :
    encode w x = encode w y ↔ x = y := by
  refine ⟨fun eq => (injective positive left right same).mp ?_,congrArg _⟩
  exact (clean positive small left).symm.trans
    ((congrArg BitVec.toNat eq).trans (clean positive small right))

theorem scalar_ok (positive : 0 < w) (small : w ≤ 134) (enough : groups w ≤ 2^d)
    (ok : Possible u x) : scalar w d (table w) x.prior (encode w x) = x := by
  rw [scalar,clean positive small ok,index,original enough (range positive ok)
    (fits positive small ok),inverse ok]

theorem parallel_ok (positive : 0 < w) (small : w ≤ 134) (enough : groups w ≤ SIMD.capacity ws)
    (ok : Possible u x) : parallel w ws (table w) x.prior (encode w x) = x := by
  have bound := range positive ok
  have hit := fun k => Layout.hit (inside bound) bound.1 k (fits positive small ok)
  have found := SIMD.result hit ws (base := 0) (Nat.zero_le _)
    (Nat.lt_of_lt_of_le bound.1 (by simpa using enough))
  simp only [parallel,clean positive small ok,index,found,loaded bound.1,recovers bound,inverse ok]

theorem valid_stream {h v : Bytes} {ts : List Token}
    (ok : Expands Group.limits h ts v) (room : i+v.length ≤ 131072) (u : Bool) :
    let z := atRow u i ts
    scalar 128 6 (table 128) z.prior (encode 128 z) = z ∧
    parallel 128 [5,6] (table 128) z.prior (encode 128 z) = z ∧
    parallel 133 [5,5] (table 133) z.prior (encode 133 z) = z := by
  have good := legal u ok room
  exact ⟨scalar_ok (w := 128) (d := 6) (by decide) (by decide) (by decide) good,
    parallel_ok (w := 128) (ws := [5,6]) (by decide) (by decide) (by decide) good,
    parallel_ok (w := 133) (ws := [5,5]) (by decide) (by decide) (by decide) good⟩

end RCompress.Zstd.Joined.Stored.Compact.Layout
