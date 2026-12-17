import RCompress.Formats.Shared.Search.DualSearch
import RCompress.Formats.Brotli.Dictionary

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

def band (d : Dictionary) (n : Nat) : Bank :=
  ⟨population d.words.depths n,d.words.fetch n⟩

def compile (rule : Policy) (d : Dictionary) (n : Nat) := plan d.transforms (band d n) rule

theorem uniform {d : Dictionary} (h : d.words.Valid) (n : Nat) : (band d n).Uniform n :=
  fun _ cap => WordList.length h cap

theorem complete {d : Dictionary} {n id : Nat} {out : Bytes} :
    (∃ j ∈ jobs d.transforms, j.accepts (band d n) out id) ↔ d.Ref n id out := by
  constructor
  · rintro ⟨j,mem,i,lt,p,r,row,hit,rfl⟩
    obtain ⟨t,slot,c⟩ :=
      (partition d.transforms j.shape p r).mp ⟨j,mem,rfl,row⟩
    have eq := recoverTransform t
    rw [c] at eq
    change j.shape.atParam p = t at eq
    rw [eq] at hit
    have ref := Dictionary.Ref.word (d := d) (index := i) (rank := r) (n := n) lt slot
    rw [← WordList.slice] at ref
    change t.run (d.words.fetch n i) = out at hit
    rw [hit] at ref
    exact ref
  · intro h
    cases h with
    | @word i rank t lo entry =>
      obtain ⟨j,mem,eq,atRank⟩ :=
        (partition d.transforms (classify t).1 (classify t).2 rank).mpr
          ⟨t,entry,rfl⟩
      refine ⟨_,mem,i,lo,_,rank,atRank,?_,rfl⟩
      rw [eq,recoverTransform,← WordList.slice]
      rfl

theorem optimal (rule : Policy) (d : Dictionary) (n : Nat) (out : Bytes) :
    Minimum (search (compile rule d n) out) (fun i => d.Ref n i out) := by
  simpa only [Minimum,complete,compile] using planSpec d.transforms (band d n) rule out

theorem located {rule : Policy} {d : Dictionary} {n id : Nat} {out : Bytes}
    (found : search (compile rule d n) out = some id) :
    id < d.capacity n ∧ d.get n id = some out ∧
    ∀ j < id, d.get n j ≠ some out := by
  obtain ⟨ref,first⟩ := (optimal rule d n out).exact found
  exact ⟨Dictionary.available.mp ⟨_,ref⟩,Dictionary.get_iff.mpr ref,
    fun j lt get => (Nat.not_le_of_gt lt) (first j (Dictionary.get_iff.mp get))⟩

theorem unavailable (rule : Policy) (d : Dictionary) (n : Nat) (out : Bytes) :
    search (compile rule d n) out = none ↔ ∀ i, d.get n i ≠ some out := by
  rw [(optimal rule d n out).absent]
  simp only [ne_eq,Dictionary.get_iff,not_exists]

end RCompress.Shared.Search
