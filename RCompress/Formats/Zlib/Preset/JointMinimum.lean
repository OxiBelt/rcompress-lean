import RCompress.Formats.Zlib.Preset.DecisionDigits

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Signature

abbrev Entries := List (Bytes × Bytes)
def classes (xs : Entries) := xs.map fun p => classify p.1 p.2

def Represents (n cap : Nat) (save : Entries → Nat) (read : Nat → Nat → Query → Bool) :=
  ∀ xs : Entries, xs.length = n →
    save xs < cap ∧ ∀ i (h : i < xs.length) q, q.Valid →
      (read (save xs) i q ↔ q.Agrees xs[i].1 xs[i].2)

def compactTable (xs : Entries) := digits (classes xs)

def answer (w i : Nat) := lookupCode (readAt w i)

theorem packed (n : Nat) : Represents n (11^n) compactTable answer := by
  intro xs len
  constructor
  · have ok := compact (classes xs)
    rwa [show (classes xs).length = n by simpa [classes]] at ok
  · intro i hit q good
    have atIndex := field (xs := classes xs) (i := i) (by simpa [classes])
    rw [classes,List.getElem?_map,List.getElem?_eq_getElem hit,Option.map_some] at atIndex
    have eq : classify xs[i].1 xs[i].2 = readAt (compactTable xs) i := Option.some.inj atIndex
    rw [answer,←eq]
    exact (achieved _ _).2 _ good

variable {n cap : Nat} {save : Entries → Nat} {read : Nat → Nat → Query → Bool}

theorem sameClasses (ok : Represents n cap save read) {x y : Entries}
    (a : x.length = n) (b : y.length = n) (eq : save x = save y) :
    classes x = classes y := by
  apply List.ext_getElem (by simp [classes,a,b])
  intro i left right
  have hx : i < x.length := by simpa [classes] using left
  have hy : i < y.length := by simpa [classes] using right
  simp only [classes,List.getElem_map]
  apply Fin.ext
  apply (indistinguishable ..).mp
  intro q h
  rw [←(ok x a).2 i hx _ h,eq,(ok y b).2 i hy _ h]

theorem examples (xs : List Code) : classes (xs.map examplePair) = xs := by
  rw [classes,List.map_map]
  apply Eq.trans _ (List.map_id (l := xs))
  apply List.map_congr_left
  intro i _
  exact Fin.ext (realized i)

theorem lower (ok : Represents n cap save read) : 11^n ≤ cap := by
  let make := fun i : Fin (11^n) => (unpackList n i.val).map examplePair
  have len (i) : (make i).length = n := by simp [make,count]
  have injective (i j : Fin (11^n)) (eq : save (make i) = save (make j)) : i = j := by
    have same := sameClasses ok (len i) (len j) eq
    unfold make at same
    rw [examples,examples] at same
    apply Fin.ext
    rw [←dense i.isLt,same,dense j.isLt]
  exact (Numbering.numbers (11^n) (Nat.pow_pos (by decide))).minimum
    (fun i => save (make i)) injective cap (fun i => (ok _ (len i)).1)

theorem optimum (n cap : Nat) : (∃ f r, Represents n cap f r) ↔ 11^n ≤ cap := by
  constructor
  · rintro ⟨_,_,ok⟩;exact lower ok
  · intro le
    exact ⟨_,_,fun xs h => ⟨Nat.lt_of_lt_of_le ((packed n xs h).1) le,(packed n xs h).2⟩⟩

end Signature

end RCompress.Zlib.Preset
