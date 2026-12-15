import RCompress.Formats.Gzip.ExtraIndex

namespace RCompress.Wire.Observation

/-- A request beginning at i covers at most w bytes.
    Beyond the known end, observations are always none. -/
def reads (w : Nat) (ps : List Nat) := ps.flatMap fun i => List.range' i w

def pull (w stop : Nat) : List Nat → List Nat
  | [] => []
  | i::is => if stop ≤ i then i::pull w (i+w) is else pull w stop is

variable {w t i : Nat} {is ps : List Nat}

theorem read_iff : i ∈ reads w ps ↔ ∃ j ∈ ps, j ≤ i ∧ i < j+w := by
  simp only [reads,List.mem_flatMap,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨j,hit,d,lt,rfl⟩;exact ⟨j,hit,by omega,by omega⟩
  · rintro ⟨j,hit,le,lt⟩;exact ⟨j,hit,i-j,by omega,by omega⟩

theorem segment (hit : i ∈ pull w t is) : i ∈ is ∧ t ≤ i := by
  induction is generalizing t with
  | nil => contradiction
  | cons x xs ih =>
    rw [pull] at hit
    split at hit
    next le =>
      rcases List.mem_cons.mp hit with rfl|mem
      · exact ⟨by simp,le⟩
      · obtain ⟨inTail,lower⟩ := ih mem
        exact ⟨List.mem_cons_of_mem _ inTail,by omega⟩
    next => exact ⟨List.mem_cons_of_mem _ (ih hit).1,(ih hit).2⟩

theorem covers (pos : 0 < w) (order : is.Pairwise (· ≤ ·)) (hit : i ∈ is)
    (eligible : t ≤ i) : i ∈ reads w (pull w t is) := by
  induction is generalizing t with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨sorted,more⟩ := List.pairwise_cons.mp order
    rw [pull]
    split
    next early =>
      by_cases next : x+w ≤ i
      · have later := (List.mem_cons.mp hit).resolve_left (by omega)
        obtain ⟨j,mem,fit⟩ := read_iff.mp (ih more later next)
        exact read_iff.mpr ⟨_,List.mem_cons_of_mem _ mem,fit⟩
      · have lower : x ≤ i := by
          rcases List.mem_cons.mp hit with rfl|tail
          · exact Nat.le_refl _
          · exact sorted _ tail
        exact read_iff.mpr ⟨x,List.mem_cons_self ..,lower,by omega⟩
    next skip =>
      have tail := (List.mem_cons.mp hit).resolve_left (by omega)
      exact ih more tail eligible

theorem separated (w t : Nat) (is : List Nat) :
    (pull w t is).Pairwise (fun i j => i+w ≤ j) := by
  induction is generalizing t with
  | nil => exact .nil
  | cons x xs ih =>
    rw [pull]
    split
    · exact .cons (fun _ mem => (segment mem).2) (ih _)
    · exact ih _

end RCompress.Wire.Observation

namespace RCompress.Wire.Observation
variable {is ps : List Nat} {w : Nat}

/-- A single contiguous request cannot distinguish two sites at
    least w apart. Remove the first request by value and recurse. -/
theorem lower (far : is.Pairwise (fun i j => i+w ≤ j))
    (cover : is ⊆ reads w ps) : is.length ≤ ps.length := by
  induction is generalizing ps with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨start,mem,le,lt⟩ := read_iff.mp (cover (List.mem_cons_self ..))
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp mem
    obtain ⟨early,rest⟩ := List.pairwise_cons.mp far
    have smaller : xs ⊆ reads w (a++b) := by
      intro i hit
      have late := early _ hit
      obtain ⟨j,used,ok,fit⟩ := read_iff.mp (cover (List.mem_cons_of_mem _ hit))
      have diff : j ≠ start := by omega
      refine read_iff.mpr ⟨j,?_,ok,fit⟩
      simpa [diff] using used
    have bound := ih rest smaller
    rw [List.length_append] at bound
    rw [List.length_cons,List.length_append,List.length_cons]
    omega

theorem optimal (pos : 0 < w) (order : is.Pairwise (· ≤ ·)) :
    is ⊆ reads w (pull w 0 is) ∧
    ∀ ps, is ⊆ reads w ps → (pull w 0 is).length ≤ ps.length :=
  ⟨fun _ hit => covers pos order hit (Nat.zero_le _),
    fun _ cover => lower (separated ..) (fun _ hit => cover (segment hit).1)⟩

theorem restart (w t : Nat) (xs ys : List Nat) :
    pull w t (xs++ys) =
      pull w t xs ++ pull w (xs.foldl (fun b i => if b ≤ i then i+w else b) t) ys := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,pull,pull,List.foldl_cons]
    split <;> simp [ih]

end RCompress.Wire.Observation

namespace RCompress.Gzip.Subfields
open Wire.Observation

theorem order (xs : List Subfield) : (marks xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [marks,List.pairwise_append]
    refine ⟨List.pairwise_le_range,List.pairwise_map.mpr (ih.imp (by intros;omega)),?_⟩
    intro i lo j hit
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hit
    rw [List.mem_range] at lo
    rw [size];omega

theorem intervals {xs : List Subfield} (ok : legal xs) {w : Nat} (pos : 0 < w) :
    Certificate directory (bytes xs) (reads w (pull w 0 (marks xs))) ∧
    ∀ ps, Certificate directory (bytes xs) (reads w ps) →
      (pull w 0 (marks xs)).length ≤ ps.length := by
  obtain ⟨covers,minimal⟩ := optimal pos (order xs)
  exact ⟨(certificate_iff ok).mpr covers,
    fun _ cert => minimal _ ((certificate_iff ok).mp cert)⟩

end RCompress.Gzip.Subfields

namespace RCompress.Gzip.Subfields
open Wire.Observation

structure Meter where
  cursor : Nat := 0
  stop : Nat := 0
  requests : Nat := 0

/-- Replay just the four addresses of the next descriptor.
    The next cursor uses the length observed at this step. -/
def Meter.step (w : Nat) (state : Meter) (d : Descriptor) : Meter :=
  let sites := (List.range 4).map (state.cursor+·)
  let cost := (pull w state.stop sites).length
  let bound := sites.foldl (fun b i => if b ≤ i then i+w else b) state.stop
  ⟨state.cursor+d.width,bound,state.requests+cost⟩

def Meter.price (w : Nat) (a : Array UInt8) :=
  (indexed a (step w) {} 0 a.size).map Meter.requests

theorem measured (w : Nat) (xs : List Subfield) (m : Meter) :
    ((xs.map project).foldl (Meter.step w) m).requests =
      m.requests+(pull w m.stop ((marks xs).map (m.cursor+·))).length := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.foldl_cons,ih,marks,List.map_append,List.map_map,restart,List.length_append]
    simp [Meter.step,Function.comp_def,project,Descriptor.width,size,Nat.add_assoc]

theorem price_eq {xs : List Subfield} (ok : valid xs) (w : Nat) :
    Meter.price w (bytes xs).toArray = some (pull w 0 (marks xs)).length := by
  have hit : indexed (bytes xs).toArray (Meter.step w) {} 0 (bytes xs).toArray.size =
      some ((xs.map project).foldl (Meter.step w) {}) := by
    exact index_iff.mpr ⟨Nat.zero_le _,_,ok,by simp,rfl,[],by simp⟩
  rw [Meter.price,hit,Option.map_some,measured]
  simp

theorem best_price {xs : List Subfield} (ok : valid xs) {w : Nat} (pos : 0 < w)
    {ps : List Nat} (cert : Certificate directory (bytes xs) (reads w ps)) :
    ∃ n, Meter.price w (bytes xs).toArray = some n ∧ n ≤ ps.length :=
  ⟨_,price_eq ok w,(intervals ok.1 pos).2 ps cert⟩

end RCompress.Gzip.Subfields

namespace RCompress.Gzip.Subfields

def layouts : List (String × List Subfield) :=
  [("empty",[]),("dense",exampleOf 16382 3),("single",exampleOf 0 65531),
   ("near",List.replicate 4096 (padding 3)),
   ("sparse",List.replicate 127 (padding 512)),
   ("odd",List.replicate 1365 [padding 1,padding 5,padding 0,padding 26] |>.flatten),
   ("variable",(List.range 1536).map fun i => padding ((i*29+3)%71))]

end RCompress.Gzip.Subfields
