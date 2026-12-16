import RCompress.Formats.Zstd.Templates.Schedule.StreamBoundary
import RCompress.Formats.Zstd.Templates.Schedule.HorizonPrice
import RCompress.Formats.Zstd.Templates.Schedule.StreamBuilder

namespace RCompress.Zstd.Templates.Schedule
open Huffman

def planned (h : Nat) (chunks : List Bytes) := wrap (process none (divide h chunks))

theorem framed (h : Nat) {chunks : List Bytes} (fits : Fits chunks) (live : chunks ≠ [])
    (rule : WindowRule) :
    Stream (Group.profile rule) (planned h chunks) chunks.flatten ∧
    (planned h chunks).length = 6+bill none (divide h chunks) := by
  obtain ⟨eq,ok,_⟩ := division h chunks
  obtain ⟨ms,path,out⟩ := packets ok none
  rw [eq] at path out
  obtain ⟨_,run,price⟩ := realizes path fits rule []
  rw [planned,out]
  refine ⟨frame_valid (shape live fits _ _ _) run,?_⟩
  rw [wrap,List.length_append,price]
  exact congrArg (·+bill none (divide h chunks)) (by decide +kernel)

theorem additive (h : Nat) {chunks : List Bytes} (fits : Fits chunks) (live : chunks ≠ []) :
    (frame chunks).length ≤ (planned h chunks).length ∧
    (planned h chunks).length ≤ (frame chunks).length+14*((chunks.length-1)/max h 1) ∧
    (planned h chunks).length ≤ 6+chunks.flatten.length+3*chunks.length := by
  have prices := budget none (divide h chunks)
  rw [(division h chunks).1] at prices
  have cap := countLimit h live
  have fallback := ceiling chunks
  rw [(framed h fits live .rfc).2,forecast fits]
  change value none (jobs chunks) ≤ _ ∧ _ at prices
  change 6+value none (jobs chunks) ≤ _ ∧ _ ≤ 6+value none (jobs chunks)+_ ∧ _
  omega

def buffered (h n : Nat) (xs : Bytes) := planned h (pieces n xs)

theorem bufferedRound (h n : Nat) (xs : Bytes) (rule : WindowRule) (k : Nat) (enough : xs.length ≤ k) :
    readSeriesFast (Group.profile rule) k (buffered h n xs) = some xs := by
  obtain ⟨eq,_,fits,live⟩ := split_spec n xs
  have sem := (framed h fits live rule).1
  rw [eq] at sem
  exact (Templates.exact ..).mpr ⟨sem,enough⟩

theorem bufferPrice (h n : Nat) (xs : Bytes) :
    (encode n xs).length ≤ (buffered h n xs).length ∧
    (buffered h n xs).length ≤ (encode n xs).length +
      14*(Group.turns xs (Group.width n)/max h 1) := by
  obtain ⟨_,len,fits,live⟩ := split_spec n xs
  have h := additive h fits live
  rw [len,Nat.add_sub_cancel] at h
  exact ⟨h.1,h.2.1⟩

end RCompress.Zstd.Templates.Schedule
