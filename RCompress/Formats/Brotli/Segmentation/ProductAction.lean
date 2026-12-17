import RCompress.Formats.Brotli.Segmentation.WholeDigitPass

namespace RCompress.Brotli.Segment

namespace Joint

theorem pushed (d x : Nat) (xs : List Nat) :
    table d (xs++[x]) = encode d (fun q => Segment.step (run q xs) x) d := by
  apply same
  intro q _
  rw [append,run_cons,run_nil]

theorem firstHalf {xs : List Nat} (old : Accepts 3 xs) {x : Nat} (live : x < 3) (a : Nat) :
    block 1 3 x (join a (table 3 xs)) 3 = join a (table 3 (xs++[x])) := by
  have eq := blockExact (f := fun q => run q xs) (k := 3) (by decide : 0 < 1)
    live (fun i h => stays old h) a
  simp only [embed,Nat.one_mul,Nat.zero_add] at eq
  rw [pushed]
  exact eq

theorem secondHalf {xs : List Nat} (old : Accepts 4 xs) {x b : Nat}
    (live : x < 4) (lo : b < 27) :
    block 27 4 x (join (table 4 xs) b) 4 = join (table 4 (xs++[x])) b := by
  have eq := blockExact (f := fun q => run q xs) (k := 4) lo
    live (fun i h => stays old h) 0
  simp only [embed,Nat.mul_zero,Nat.add_zero] at eq
  rw [pushed]
  exact eq

theorem push {ts : List Tag} (ok : Legal ts) {a : Tag} (live : a ∈ alphabet) :
    transform a (code ts) = code (ts++[a]) := by
  obtain ⟨s,f⟩ := validTags ok
  obtain ⟨u,v⟩ := widths live
  have h := validTable (append_ok f (show Accepts 3 [a.2] by simp [Accepts,v]))
  simp only [transform,code,List.map_append,List.map_singleton,firstHalf f v,secondHalf s u h]

theorem pushByte (xs : Bytes) (x : UInt8) :
    transform (tag x) (paired xs) = paired (xs++[x]) := by
  rw [paired,paired,List.map_append,List.map_singleton,push (admissible _) (actual _)]

def serial (xs : Bytes) := xs.foldl (fun q x => transform (tag x) q) (code [])

theorem follows (xs : Bytes) : serial xs = paired xs := by
  have go (prev : Bytes) :
      xs.foldl (fun q x => transform (tag x) q) (paired prev) = paired (prev++xs) := by
    induction xs generalizing prev with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,pushByte,ih,List.append_assoc];rfl
  exact go []

theorem seed : code [] = 6177 := by decide +kernel

end Joint

end RCompress.Brotli.Segment
