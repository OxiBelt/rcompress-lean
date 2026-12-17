import RCompress.Formats.Shared.Search.Trade.ExactPolicySet
import RCompress.Formats.Brotli.Reference.CapacityGap

namespace RCompress.Shared.Search.Trade
open Brotli Share

open Brotli.Scalars (Mask)

def postBits (rs : List Row) := 25*(ranks rs).size
def wordBits (table : WordTable) := 36*table.size+8*footprint table
def reserve (w : Nat) (f : Family) (n : Nat) := w*(36+8*f.extent n)

theorem postBound (rs : List Row) : postBits rs ≤ 25*slots rs.length :=
  Nat.mul_le_mul_left _ (keyBound rs)

theorem wordBound {b : Bank} {n : Nat} (good : b.Uniform n) (f : Family) :
    wordBits (b.compile f) ≤ reserve b.size f n := by
  have le := b.count f
  rw [wordBits,(payload good f).1,reserve,Nat.mul_add,Nat.mul_comm b.size 36,
    ← Nat.mul_assoc b.size 8,Nat.mul_comm b.size 8,Nat.mul_assoc 8]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ le)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le))

theorem postFits {d : Dictionary} (ok : wellFormed d) {j : Job}
    (mem : j ∈ jobs d.transforms) {m : Mask.Code} {r : Nat}
    (stored : (ranks j.rows)[m]? = some r) : m.val < 2^17 ∧ r < 2^8 := by
  have eq := Mask.decodeEncode m
  rw [← eq] at stored
  obtain ⟨⟨p,row,_⟩,_⟩ := (rankMinimum j.rows (Mask.unpack m)).exact stored
  obtain ⟨_,h,_⟩ := (partition ..).mp ⟨j,mem,rfl,row⟩
  have index := (Array.getElem?_eq_some_iff.mp h).choose
  have := ok.2.2.1
  change r < d.transforms.size at index
  constructor <;> omega

theorem wordFits {d : Dictionary} {n : Nat} (ok : wellFormed d) (f : Family)
    {k : Search.Key} {i : Nat} (found : ((band d n).compile f)[k]? = some i) :
    k.1.length = f.extent n ∧ k.2 < 2^21 ∧ i < 2^15 := by
  have source := ((Directory.best ((band d n).entries f) k).exact found).1
  obtain ⟨lo,rfl⟩ := (Bank.locations ..).mp source
  have shape := sourceExtent f ((band d n).word i)
  rw [uniform ok.1 _ i lo] at shape
  have size := Brotli.Singleton.Boundary.sizes ok n
  change i < population d.words.depths n at lo
  exact ⟨shape.1,shape.2,by omega⟩

def model (w n : Nat) (targets : List Bytes) : Tariffs := fun f =>
  if w = 0 ∨ f.extent n = 0 then ⟨.zero,fun _ _ => .zero⟩
  else ⟨⟨w,0,reserve w f n⟩,fun j p =>
    let t := j.rows.length
    let q := Pricing.demand n targets j
    match p with
    | .scan => ⟨0,w*t*q,0⟩
    | .post => ⟨4*t,w*q,25*slots t⟩
    | .project => ⟨0,t*q,0⟩⟩

def profiles (b : Bank) (n : Nat) (targets : List Bytes) (js : List Job) :=
  frontier (model b.size n targets) js

end RCompress.Shared.Search.Trade
