import RCompress.Spec.DelayedChoice
import RCompress.Algorithms.RecentPolicy

namespace RCompress.Brotli.Encode.Late
open LZ Wire

def repeated (n : Nat) := List.replicate n (65 : UInt8)
def size (n : Nat) := 18+2*n

theorem combine (a b : Nat) : repeated a ++ repeated b = repeated (a+b) :=
  List.replicate_append_replicate

theorem repeats {m d : Nat} (positive : 0 < d) (fit : d ≤ m) (n : Nat) :
    Copy (repeated m) d (repeated n) := by
  unfold repeated
  refine ⟨positive,by simpa,?_⟩
  intro i pos
  rw [List.length_replicate] at pos
  rw [List.replicate_append_replicate,List.length_replicate,List.getElem?_replicate_of_lt pos,
    List.getElem?_replicate_of_lt (by omega)]

theorem finish (b : Bool) (m k : Nat) (plenty : 15 ≤ m) :
    Meaning (limits 16 2) (repeated m) (body b k) (repeated (2*k+3)) := by
  induction k generalizing m with
  | zero =>
    let d := if b then 11 else 15
    have legal : Range (limits 16 2) d 3 := by unfold d;split <;> decide
    have copy : Copy (repeated m ++ []) d (repeated 3) := by
      rw [List.append_nil];exact repeats (by unfold d;split <;> omega) (by unfold d;split <;> omega) _
    have got := Meaning.copy legal (show (repeated 3).length = 3 from rfl) copy (.nil _)
    rw [List.append_nil,List.nil_append] at got
    exact got
  | succ k ih =>
    have legal : Range (limits 16 2) 4 2 := by decide
    have copy : Copy (repeated m ++ []) 4 (repeated 2) := by
      rw [List.append_nil];exact repeats (by decide) (by omega) _
    have tail := ih (m+2) (by omega)
    rw [← combine] at tail
    have made := Meaning.copy legal rfl copy (by rw [List.append_nil];exact tail :
      Meaning (limits 16 2) (repeated m ++ [] ++ repeated 2) (body b k) (repeated (2*k+3)))
    rw [List.nil_append,combine,show 2+(2*k+3) = 2*(k+1)+3 by omega] at made
    exact made

theorem valid (b : Bool) (k : Nat) :
    Meaning (limits 16 2) [] (program b k) (repeated (size k)) := by
  have first : Copy ([] ++ repeated 13) 4 (repeated 2) := repeats (by decide) (by decide) _
  have tail := finish b 15 k (Nat.le_refl _)
  have ok := Meaning.copy (p := limits 16 2) (by decide) rfl first tail
  rw [combine,combine,show 13+(2+(2*k+3)) = size k by unfold size;omega] at ok
  exact ok

theorem delay (k : Nat) (xs ys : List Packet)
    (one : admissible {} (program false k) xs)
    (two : admissible {} (program true k) ys) :
    (program false k).length = (program true k).length ∧
    (program false k).take (k+1) = (program true k).take (k+1) ∧ xs.head? ≠ ys.head? := by
  rw [(unique ..).mp one,(unique ..).mp two]
  have firstPart (b : Bool) :
      (program b k).take (k+1) = first :: List.replicate k middle := by
    rw [program,List.take_succ_cons,body,List.take_append_of_le_length (by simp :
      k ≤ (List.replicate k middle).length),List.take_replicate,Nat.min_self]
  rw [firstPart,firstPart]
  exact ⟨by simp [program,body],rfl,by change some keep ≠ some move;decide +kernel⟩

end RCompress.Brotli.Encode.Late
