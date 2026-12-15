import RCompress.Formats.Gzip.GIntervalModel

namespace RCompress.Wire.Observation

/-- Reading one line reveals all in-bounds bytes mapped to it. -/
def resident (line : Nat → Nat) (n : Nat) (loads : List Nat) :=
  (List.range n).filter (fun i => decide (line i ∈ loads))

def monotone (line : Nat → Nat) := ∀ i j, i ≤ j → line i ≤ line j

def lineAt (w phase i : Nat) := (phase+i)/w

def misses (line : Nat → Nat) (sites : List Nat) := pull 1 0 (sites.map line)

theorem rises (w phase : Nat) : monotone (lineAt w phase) :=
  fun _ _ le => Nat.div_le_div_right (Nat.add_le_add_left le _)

theorem covered {line : Nat → Nat} {n : Nat} {sites loads : List Nat}
    (inside : ∀ i ∈ sites, i < n) :
    sites ⊆ resident line n loads ↔ sites.map line ⊆ reads 1 loads := by
  constructor
  · intro sub j hit
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hit
    have seen := of_decide_eq_true (List.mem_filter.mp (sub mem)).2
    exact read_iff.mpr ⟨_,seen,Nat.le_refl _,Nat.lt_succ_self _⟩
  · intro sub i hit
    obtain ⟨j,mem,l,h⟩ := read_iff.mp (sub (List.mem_map.mpr ⟨i,hit,rfl⟩))
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (inside i hit),
      decide_eq_true (by rw [show line i = j by omega];exact mem)⟩

theorem grouped {line : Nat → Nat} (inc : monotone line) {n : Nat} {sites : List Nat}
    (inside : ∀ i ∈ sites, i < n) (order : sites.Pairwise (· ≤ ·)) :
    sites ⊆ resident line n (misses line sites) ∧
    ∀ loads, sites ⊆ resident line n loads → (misses line sites).length ≤ loads.length := by
  have sorted : (sites.map line).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (order.imp (fun h => inc _ _ h))
  obtain ⟨sure,best⟩ := optimal (by decide : 0 < 1) sorted
  exact ⟨(covered inside).mpr sure,fun ps ok => best ps ((covered inside).mp ok)⟩

theorem strict (line : Nat → Nat) (sites : List Nat) :
    (misses line sites).Pairwise (· < ·) :=
  separated 1 0 _

end RCompress.Wire.Observation

namespace RCompress.Gzip.Subfields
open Wire.Observation

theorem aligned {xs : List Subfield} (ok : legal xs)
    {line : Nat → Nat} (inc : monotone line) :
    Certificate directory (bytes xs)
      (resident line (bytes xs).length (misses line (marks xs))) ∧
    ∀ loads, Certificate directory (bytes xs) (resident line (bytes xs).length loads) →
      (misses line (marks xs)).length ≤ loads.length := by
  have inside : ∀ i ∈ marks xs, i < (bytes xs).length := fun _ => marked
  obtain ⟨sure,least⟩ := grouped inc inside (order xs)
  exact ⟨(certificate_iff ok).mpr sure,fun _ seen => least _ ((certificate_iff ok).mp seen)⟩

end RCompress.Gzip.Subfields

namespace RCompress.Gzip.Subfields
open Wire.Observation

def Meter.group (line : Nat → Nat) (state : Meter) (d : Descriptor) : Meter :=
  let sites := (List.range 4).map (fun i => line (state.cursor+i))
  let cost := (pull 1 state.stop sites).length
  let bound := sites.foldl (fun b i => if b ≤ i then i+1 else b) state.stop
  ⟨state.cursor+d.width,bound,state.requests+cost⟩

def Meter.lines (line : Nat → Nat) (a : Array UInt8) :=
  (indexed a (group line) {} 0 a.size).map Meter.requests

theorem grouped_price (line : Nat → Nat) (xs : List Subfield) (m : Meter) :
    ((xs.map project).foldl (Meter.group line) m).requests =
      m.requests+(pull 1 m.stop ((marks xs).map fun i => line (m.cursor+i))).length := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.foldl_cons,ih,marks,List.map_append,List.map_map,restart,List.length_append]
    simp [Meter.group,Function.comp_def,project,Descriptor.width,size,Nat.add_assoc]

theorem lines_eq {xs : List Subfield} (ok : valid xs) (line : Nat → Nat) :
    Meter.lines line (bytes xs).toArray = some (misses line (marks xs)).length := by
  have hit : indexed (bytes xs).toArray (Meter.group line) {} 0 (bytes xs).toArray.size =
      some ((xs.map project).foldl (Meter.group line) {}) := by
    exact index_iff.mpr ⟨Nat.zero_le _,_,ok,by simp,rfl,[],by simp⟩
  rw [Meter.lines,hit,Option.map_some,grouped_price]
  simp [misses]

theorem aligned_minimum {xs : List Subfield} (ok : valid xs)
    {line : Nat → Nat} (inc : monotone line) {ps : List Nat}
    (cert : Certificate directory (bytes xs) (resident line (bytes xs).length ps)) :
    ∃ n, Meter.lines line (bytes xs).toArray = some n ∧ n ≤ ps.length :=
  ⟨_,lines_eq ok line,(aligned ok.1 inc).2 ps cert⟩

end RCompress.Gzip.Subfields
