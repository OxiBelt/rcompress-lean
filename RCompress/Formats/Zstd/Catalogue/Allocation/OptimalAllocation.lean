import RCompress.Formats.Zstd.Catalogue.Allocation.FieldAccounting
import RCompress.Formats.Zstd.Catalogue.Allocation.OrderedMinimum

namespace RCompress.Zstd.Catalogue.Allocation
open Relabel

def solve (fs : List Frame) (ids pool : List Nat) : Route :=
  pairUp (prioritize (frequency fs) ids) (cheapest pool)

structure Menu (ids pool : List Nat) : Prop where
  unique : ids.Nodup
  slots : pool.Nodup
  enough : ids.length ≤ pool.length

def Feasible (ids pool : List Nat) (f : Route) :=
  Injects ids pool f ∧ AgreesOff ids f id

variable {ids pool : List Nat} {f : Route}

theorem chosen (menu : Menu ids pool) (fs : List Frame) :
    Feasible ids pool (solve fs ids pool) := by
  have a := prioritizePerm (frequency fs) ids
  have b := cheapestPerm pool
  constructor
  · exact (injects (a.nodup_iff.mpr menu.unique) (b.nodup_iff.mpr menu.slots)
      (by rw [a.length_eq,b.length_eq];exact menu.enough)).permute a b
  · intro i miss
    exact pairOther (fun mem => miss (a.mem_iff.mp mem)) _

theorem best (menu : Menu ids pool) (possible : Feasible ids pool f) (fs : List Frame) :
    fieldCost (solve fs ids pool) fs ≤ fieldCost f fs := by
  let hot := prioritize (frequency fs) ids
  let cheap := cheapest pool
  have a : hot.Perm ids := prioritizePerm ..
  have b : cheap.Perm pool := cheapestPerm ..
  have unique := a.nodup_iff.mpr menu.unique
  have size : hot.length ≤ cheap.length := by rw [a.length_eq,b.length_eq];exact menu.enough
  have other := possible.1.permute a.symm b.symm
  have agree : AgreesOff hot (solve fs ids pool) f := by
    intro i miss
    have out : i ∉ ids := fun mem => miss (a.mem_iff.mpr mem)
    exact ((chosen menu fs).2 _ out).trans (possible.2 _ out).symm
  have cheaper := orderedMinimum (decreasing (frequency fs) ids) (increasing pool)
    other.1 other.2 (by simp [hot])
  rw [billed fs unique,billed fs unique,remainder agree]
  apply Nat.add_le_add_right
  change invoice charge (hot.map _) (hot.map (pairUp hot cheap)) ≤ _
  rw [pairImage unique size,← List.length_map (f := frequency fs) (as := hot),trim]
  exact cheaper

end RCompress.Zstd.Catalogue.Allocation
