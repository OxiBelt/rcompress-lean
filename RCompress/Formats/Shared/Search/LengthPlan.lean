import RCompress.Formats.Shared.Search.GatedPlan
import RCompress.Formats.Shared.Search.DirectScan
import RCompress.Formats.Shared.Search.ProbeBudget

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

namespace Length

abbrev Table := List Page

def buildAt (rule : Policy) (d : Dictionary) (n : Nat) : Table :=
  let b := band d n
  if b.size = 0 then [] else (jobs d.transforms).map fun j => preparePage b n j rule

def askAt (t : Table) (out : Bytes) :=
  let m := out.length
  reduce t fun q => q.ask m out

theorem rowExact {d : Dictionary} (valid : d.words.Valid) (rule : Policy)
    (n : Nat) (out : Bytes) :
    askAt (buildAt rule d n) out = search (compile rule d n) out := by
  unfold buildAt
  dsimp only
  split
  next empty =>
    have zero : d.capacity n = 0 := by
      change (band d n).size * _ = _
      rw [empty,Nat.zero_mul]
    have miss : ∀ i, d.get n i ≠ some out := by
      intro i h
      have lt := Dictionary.available.mp ⟨_,Dictionary.get_iff.mp h⟩
      omega
    rw [(unavailable ..).mpr miss]
    rfl
  next =>
    apply equal
    intro k
    simp only [askAt,search,compile,plan,reduce_iff,List.mem_map]
    constructor
    · rintro ⟨q,⟨j,mem,rfl⟩,h⟩
      exact ⟨_,⟨j,mem,rfl⟩,by rw [agree (uniform valid n)] at h;exact h⟩
    · rintro ⟨q,⟨j,mem,rfl⟩,h⟩
      exact ⟨_,⟨j,mem,rfl⟩,by rw [agree (uniform valid n)];exact h⟩

theorem rowMinimum {d : Dictionary} (valid : d.words.Valid) (rule : Policy)
    (n : Nat) (out : Bytes) :
    Minimum (askAt (buildAt rule d n) out) (fun i => d.Ref n i out) := by
  rw [rowExact valid]
  exact optimal rule d n out

theorem rowReference {d : Dictionary} (valid : d.words.Valid) (rule : Policy)
    (n : Nat) (out : Bytes) : askAt (buildAt rule d n) out = direct d n out := by
  rw [rowExact valid,reference]

def probesIn : Plan → Nat
  | .words b _ _ => b.size
  | .transforms _ _ _ rs => rs.length

def Page.cost (p : Page) (out : Bytes) :=
  match p with
  | .constant .. => 0
  | .lookup m q =>
    if out.length = m ∧ (peel q.shape.lead q.shape.trail out).isSome then probesIn q.plan else 0

def costAt (t : Table) (out : Bytes) := (t.map (fun p => p.cost out)).sum

theorem arranged (b : Bank) (j : Job) (s : Side) :
    probesIn (arrange s b j) = probes b.size j s := by cases s <;> rfl

theorem pageCharge (b : Bank) (n : Nat) (j : Job) (rule : Policy) (out : Bytes) :
    (preparePage b n j rule).cost out =
    if route j.shape out.length = .exact n ∧
      (peel j.shape.lead j.shape.trail out).isSome then
        probes b.size j (rule b.size j) else 0 := by
  simp only [preparePage,exactLength]
  split
  next eq => simp [Page.cost,eq]
  next live =>
    have pos := Nat.pos_of_ne_zero live
    simp [Page.cost,Job.prepare,arranged,pos,eq_comm (a := out.length)]

end Length

end RCompress.Shared.Search
