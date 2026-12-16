import RCompress.Formats.Zstd.Templates.Schedule.Robust.CommittedPaths

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

def committed (xs : List Bytes) :=
  segment false none (predict xs).marks xs.length xs
def installed (xs : List Bytes) := exitState none (predict xs).marks

/-- Even the competitor may choose the suffix blocks with full
    knowledge of all remaining chunks. The prefix is already fixed. -/
def Competes (xs : List Bytes) (bs : List Block) (t : State) (r : Nat) :=
  ∀ ys : List Bytes, Fits ys → ys ≠ [] →
    ∃ tail last, Locked t ys tail last ∧ (wrap (bs++tail)).length ≤ (frame (xs++ys)).length+r

theorem realPrefix (xs : List Bytes) :
    Locked none xs (committed xs) (installed xs) ∧
    (Group.body (committed xs)).length = (predict xs).cost :=
  segmentSpec (minimax none (jobs xs)).1 false

theorem finalRender (s : State) (ms : List Mark) (xs : List Bytes) (count : Nat) :
    segment true s ms count xs = render s ms count xs := by
  induction xs generalizing s ms count with
  | nil => rfl
  | cons x xs ih => simp [segment,render,ih]

theorem appFits {xs ys : List Bytes} (x : Fits xs) (y : Fits ys) : Fits (xs++ys) := by
  intro a hit
  exact (List.mem_append.mp hit).elim (x a) (y a)

theorem controlled {xs : List Bytes} (ok : Fits xs) :
    Competes xs (committed xs) (installed xs) (predict xs).risk := by
  intro ys fit nonempty
  let s := installed xs
  have p := (optimalAt s (jobs ys)).1
  have locked := (segmentSpec p true).1
  rw [finalRender] at locked
  refine ⟨_,_,locked,?_⟩
  have cap := compare (appFits ok fit) (by simp [nonempty])
  rw [respond,continueWith,show ys.isEmpty = false by simp [nonempty]] at cap
  exact cap

theorem wrapLower (a : List Block) {ys : List Bytes} {b : List Block} {t u : State}
    (r : Locked t ys b u) :
    6+(Group.body a).length+value t (jobs ys) ≤ (wrap (a++b)).length := by
  obtain ⟨_,_,right,_,bound⟩ := project r
  have d := (optimalAt _ _).2 _ _ right
  have six : plainHeader.bytes.length = 6 := by decide +kernel
  simp only [wrap,Group.body,List.flatMap_append,List.length_append,six] at bound ⊢
  omega

end Robust

end RCompress.Zstd.Templates.Schedule
