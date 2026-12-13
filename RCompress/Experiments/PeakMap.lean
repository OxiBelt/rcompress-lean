import RCompress.Experiments.PeakCategory

namespace RCompress.Brotli.Limit.Peak
open Wire PrefixCode Run Run.Aux

def filler := [15,1,2,3,4,5,6,7] ++ List.replicate 9 0

def mapWidths := filler ++ List.replicate 255 15

theorem mapInput : Input 272 mapWidths := by
  have good : ∀ i ∈ filler, i ≤ 15 := by decide +kernel
  have bounded : ∀ i ∈ mapWidths, i ≤ 15 := List.forall_mem_append.mpr
    ⟨good,by intro i h;rw [List.eq_of_mem_replicate h];decide⟩
  refine ⟨by decide +kernel,bounded,?_,?_⟩
  · rw [← mass_eq bounded]
    decide +kernel
  · unfold Closed;decide +kernel

def mapCode := treeOf mapWidths
def idTag (i : Nat) := if i = 0 then 0 else i+16

theorem idWidth {i : Nat} (lo : i < 256) : width mapWidths (idTag i) = 15 := by
  by_cases zero : i = 0
  · subst i;rfl
  rw [idTag,ite_eq_right zero,width,mapWidths,List.getElem?_append_right
    (by rw [show filler.length = 17 from rfl];omega),show filler.length = 17 from rfl,
    List.getElem?_replicate_of_lt (by omega)]
  rfl

def idBits (i : Nat) := mapCode.word (idTag i)

theorem idCost {i : Nat} (low : i < 256) : (idBits i).length = 15 :=
  (word_length mapInput _).trans (idWidth low)

set_option maxRecDepth 2048 in
theorem emitId {i : Nat} (low : i < 256) (r : Bits) :
    (mapRun mapCode 16).run (idBits i ++ r) = some ((i,1),r) := by
  have active : mapCode.Active (idTag i) := book_active (i := idTag i) mapInput (by rw [idWidth low];decide)
  rw [mapRun,Grammar.run_bind,idBits,Code.consume active,Option.bind_some]
  by_cases zero : i = 0
  · subst i;rfl
  · simp [idTag,zero,show ¬i+16 ≤ 16 by omega]

def mapBody (xs : List Nat) := xs.flatMap idBits
def ones (xs : List Nat) := xs.map fun i => (i,1)

theorem body (xs : List Nat) (valid : ∀ i ∈ xs, i < 256) (r : Bits) :
    (mapRuns mapCode 16 xs.length).run (mapBody xs ++ r) = some (ones xs,r) ∧
      (mapBody xs).length = 15*xs.length ∧ MTF.expand (ones xs) = xs := by
  induction xs with
  | nil => exact ⟨by rw [mapRuns];rfl,rfl,rfl⟩
  | cons i xs ih =>
    obtain ⟨lo,ok⟩ := List.forall_mem_cons.mp valid
    obtain ⟨more,len,eq⟩ := ih ok
    have step : mapBody (i::xs) = idBits i ++ mapBody xs := rfl
    refine ⟨?_,?_,?_⟩
    · rw [step,List.append_assoc,List.length_cons,mapRuns]
      simp only [Nat.succ_ne_zero,↓reduceIte,Grammar.run_bind,emitId lo,Option.bind_some,
        Nat.succ_sub_one,show 0 < 1 by decide, show 1 ≤ xs.length+1 by omega,true_and, more]
      simp [ones]
    · rw [step,List.length_append,idCost lo,len,List.length_cons];omega
    · change [i] ++ MTF.expand (ones xs) = _;rw [eq];rfl

def positions (n : Nat) := List.range 256 ++ List.replicate (n-256) 0

theorem inventory {n : Nat} (enough : 256 ≤ n) :
    (positions n).length = n ∧ ∀ i, i ∈ positions n ↔ i < 256 := by
  simp [positions];omega

def mapWire (n : Nat) :=
  [true] ++ low 4 15 ++ (bits mapWidths ++ (mapBody (positions n) ++ [false]))

theorem costMap {n : Nat} (enough : 256 ≤ n) : (mapWire n).length = mapBits n := by
  obtain ⟨len,ok⟩ := inventory enough
  have size := (body (positions n) (fun i => (ok i).mp) []).2.1
  have full := (sharp mapInput).2
  rw [mapWire,List.length_append,List.length_append,List.length_append,
    List.length_append,low_length,size,len,full,show mapWidths.length = 272 by decide +kernel]
  simp [mapBits,allowance];omega

set_option maxRecDepth 2048 in
theorem map_read {n : Nat} (enough : 256 ≤ n) (r : Bits) :
    (contextMap n 256).run (mapWire n ++ r) = some ((positions n).toArray,r) := by
  obtain ⟨len,ok⟩ := inventory enough
  obtain ⟨read,_,same⟩ := body (positions n) (fun i => (ok i).mp) (false::r)
  rw [len] at read
  have coversAll := covers_iff.mpr ok
  have begin (s : Bits) : mapRLE.run (true :: (low 4 15 ++ s)) = some (16,s) := rfl
  have trees (s : Bits) : (prefixCode (256+16)).run (bits mapWidths ++ s) =
      some (mapCode,s) := header_read mapInput _
  simp only [mapWire,List.append_assoc,List.cons_append,List.nil_append,contextMap,Grammar.run_bind,
    show ¬256 = 1 by decide,↓reduceIte,begin,Option.bind_some,trees,read,Grammar.run_bit,
    Bool.false_eq_true,Grammar.run_pure,same,len,coversAll,and_self]

end RCompress.Brotli.Limit.Peak
