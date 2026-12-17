import RCompress.Formats.Zstd.Catalogue.Allocation.OptimalAllocation

import Std

namespace RCompress.Zstd.Catalogue.Allocation
open Relabel

abbrev Counts := Std.TreeMap Nat Nat

def addFrame (t : Counts) : Frame → Counts
  | .skip .. => t
  | .standard h _ _ => t.insert h.dictionary (t.getD h.dictionary 0 + 1)

def census (fs : List Frame) : Counts := fs.foldl addFrame {}

theorem countFold (t : Counts) (fs : List Frame) (i : Nat) :
    (fs.foldl addFrame t).getD i 0 = t.getD i 0 + (requests fs).count i := by
  induction fs generalizing t with
  | nil => simp [requests]
  | cons fr fs ih =>
    cases fr with
    | skip => rw [List.foldl_cons,addFrame,ih,requests]
    | standard h bs cs =>
      rw [List.foldl_cons,ih,requests,List.count_cons,addFrame,Std.TreeMap.getD_insert]
      by_cases eq : h.dictionary = i
      · rw [eq]
        simp
        omega
      · simp [eq]

theorem counts (fs : List Frame) (i : Nat) :
    (census fs).getD i 0 = frequency fs i := by
  rw [census,countFold,frequency]
  simp [Std.TreeMap.getD_eq_getD_getElem?]

theorem nodes (fs : List Frame) (t : Counts) :
    (fs.foldl addFrame t).size ≤ t.size + (requests fs).length := by
  induction fs generalizing t with
  | nil => simp [requests]
  | cons fr fs ih =>
    cases fr with
    | skip => exact ih t
    | standard h bs cs =>
      rw [List.foldl_cons,addFrame,requests,List.length_cons]
      apply Nat.le_trans (ih _)
      have high := Std.TreeMap.size_insert_le (t := t) (k := h.dictionary)
        (v := t.getD h.dictionary 0 + 1)
      omega

theorem byTree (fs : List Frame) (ids : List Nat) :
    prioritize (fun i => (census fs).getD i 0) ids = prioritize (frequency fs) ids :=
  congrArg (fun f => prioritize f ids) (funext (counts fs))

end RCompress.Zstd.Catalogue.Allocation
