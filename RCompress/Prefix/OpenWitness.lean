import RCompress.Prefix.OpenProfile
import RCompress.Formats.Zstd.Huffman.TreeTraining

namespace RCompress.PrefixCode.Threshold
open Zstd.Huffman

variable {ws pre xs : List Nat} {p k : Nat}

theorem build (path : Path p xs) (split : ws = pre ++ widths p k xs)
    (early : ∀ w ∈ pre, w ≤ k) (init : used ws k + p = 2^k) :
    trace ws k xs.length = xs ∧ used ws (k+xs.length+1) = 2^(k+xs.length+1) := by
  induction xs generalizing p k pre with
  | nil =>
    have absent : k+1 ∉ pre := fun m => by have := early _ m; omega
    have count : ws.count (k+1) = 2*p := by
      rw [split,widths,List.count_append,List.count_eq_zero.mpr absent]
      simp
    refine ⟨rfl,?_⟩
    simp only [List.length_nil,Nat.add_zero,used,Nat.pow_succ,count]
    omega
  | cons a xs ih =>
    obtain ⟨cap,tail⟩ := path
    have absent : k+1 ∉ pre := fun m => by have := early _ m; omega
    have late : k+1 ∉ widths a (k+1) xs := fun m => by have := range_widths m; omega
    have count : ws.count (k+1) = 2*p-a := by
      rw [split,widths,List.count_append,List.count_append,List.count_eq_zero.mpr absent,
        List.count_eq_zero.mpr late]
      simp
    let added := List.replicate (2*p-a) (k+1)
    have step : used ws (k+1)+a = 2^(k+1) := by rw [used,Nat.pow_succ]; omega
    have shape : ws = pre ++ added ++ widths a (k+1) xs := by
      rw [List.append_assoc]; exact split
    have before : ∀ w ∈ pre ++ added, w ≤ k+1 := by
      intro w hit
      rcases List.mem_append.mp hit with x | y
      · exact Nat.le_succ_of_le (early _ x)
      · exact Nat.le_of_eq (List.mem_replicate.mp y).2
    obtain ⟨recEq,filled⟩ := ih tail shape before step
    have pop : openAt ws (k+1) = a := by simp only [openAt,base]; omega
    rw [List.length_cons,trace,pop,recEq,show k+(xs.length+1) = k+1+xs.length by omega]
    exact ⟨rfl,filled⟩

def realize (xs : List Nat) := widths 1 0 xs

theorem realize_exact (legal : Legal 10 1 254 xs) :
    Full (realize xs) ∧ profile (realize xs) = xs := by
  obtain ⟨len,path,sum⟩ := legal
  obtain ⟨traceEq,capacity⟩ := build (ws := realize xs) (pre := []) (k := 0)
    path rfl (by simp) rfl
  rw [len] at traceEq capacity
  have bound : ∀ n ∈ realize xs, n ≤ 11 := by
    intro n mem
    have := range_widths mem
    omega
  have size : (realize xs).length ≤ 256 := by rw [realize,length_widths path]; omega
  exact ⟨⟨⟨Nat.le_of_eq capacity,bound⟩,capacity,size⟩,traceEq⟩

theorem canonical (legal : Legal 10 1 254 xs) :
    ∃ book : Book, book.widths = realize xs ∧
      Complete (Training.spell book.widths book.depth) book.widths book.depth ∧
      profile book.widths = xs := by
  obtain ⟨⟨fit,capacity,len⟩,sigEq⟩ := realize_exact legal
  have pos : 0 < (realize xs).length := by rw [realize,length_widths legal.2.1]; omega
  obtain ⟨hit,range⟩ := Training.peak (List.ne_nil_of_length_pos pos)
  have le := fit.2 _ hit
  have filled := Training.scaleDown le range capacity
  have last : 0 < width (realize xs) ((realize xs).length-1) := by
    rw [width,List.getElem?_eq_getElem (by omega),Option.getD_some]
    exact (range_widths (List.getElem_mem ..)).1
  have complete := Training.express filled hit range le len last
  exact ⟨⟨realize xs,_,complete.capacity.1⟩,rfl,complete,sigEq⟩

/-- Every legal open-node trace has a complete wire book, including
    the high-slot profiles that do not fit the direct nibble format. -/
theorem reachable (legal : Legal 10 1 254 xs) :
    ∃ book : Book, ∃ data, BookSpec book data ∧ data.length ≤ 108 ∧
      profile book.widths = xs := by
  obtain ⟨book,_,complete,sigEq⟩ := canonical legal
  obtain ⟨encoded,sz,cap⟩ := Dyadic.send_spec complete
  exact ⟨book,_,⟨_,encoded,complete⟩,by omega,sigEq⟩

end RCompress.PrefixCode.Threshold
