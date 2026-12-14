import RCompress.Cost.MemberRestart

namespace RCompress.Deflate.Collect

theorem traffic {bs : Bytes} {k n : Nat} {fs : List Entry} (hit : baseline k bs = some (fs,n)) :
    file k bs = some fs ∧ bs.length+10*fs.length*(fs.length-1) ≤ n ∧
      n+10*fs.length*(fs.length-1) ≤ fs.length*bs.length := by
  have matched := compare k bs
  rw [hit,Option.map_some] at matched
  rw [baseline] at hit
  split at hit
  next => contradiction
  next =>
    obtain ⟨_,eq,_,low,hi⟩ := range (Nat.le_refl _) hit
    rw [List.length_nil,Nat.zero_add] at eq
    rw [eq];exact ⟨matched.symm,low,hi⟩

def costs (n : Nat) := 10*n*(n+1)

theorem quadratic (n : Nat) (positive : 0 < n) :
    let bs := (List.replicate n smallest).flatten
    ∃ fs, fs.length = n ∧ file 0 bs = some fs ∧ bs.length = 20*n ∧
      baseline 0 bs = some (fs,costs n) := by
  intro bs
  obtain ⟨_,len,fs,valid,size⟩ := repeated n
  have nonempty : bs ≠ [] := List.ne_nil_of_length_pos (by unfold bs;omega)
  have good := (file_iff (k := 0)).mpr ⟨nonempty,_,valid,Nat.le_refl _⟩
  refine ⟨_,size,good,len,?_⟩
  have eq := compare 0 bs
  rw [good] at eq
  obtain ⟨⟨_,fee⟩,hit,same⟩ := Option.map_eq_some_iff.mp eq
  cases same
  obtain ⟨_,low,high⟩ := traffic hit
  change bs.length = 20*n at len
  rw [size,len] at low high
  have diff : 10*n*(n-1)+10*n = 10*n*n := by
    rw [← Nat.mul_succ,show (n-1).succ = n by omega]
  have mul : n*(20*n) = 2*(10*n*n) := by
    rw [Nat.mul_comm n (20*n),← Nat.mul_assoc,← Nat.mul_assoc]
  have out : fee = costs n := by unfold costs;rw [Nat.mul_succ];omega
  rw [hit,out]

end RCompress.Deflate.Collect
