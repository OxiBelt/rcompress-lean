import RCompress.Formats.Deflate.AliasReuse

namespace RCompress.Deflate.Variant.Learn
open LZ Wire PrefixCode RCompress.Deflate.Dynamic

def weights (ts : List Token) := histogram (Training.llCount ts) (Training.left ts)

def collapse (ws : List Nat) :=
  (ws.take 285).set 284 (PrefixCode.width ws 284 + PrefixCode.width ws 285)

variable {ts : List Token}

theorem within (valid : Ready fixedLL fixedD ts) :
    ∀ i ∈ Training.left ts, i < Training.llCount ts := by
  obtain ⟨_,path⟩ := witness valid (List.replicate 32768 0)
    (by rw [List.length_replicate];exact Nat.le_refl _)
  exact Training.extent_live (Training.left_range path)

theorem value (valid : Ready fixedLL fixedD ts) (i : Nat) :
    PrefixCode.width (weights ts) i = (Training.left ts).count i := by
  by_cases inside : i < Training.llCount ts
  · exact frequency _ inside
  have absent : i ∉ Training.left ts := fun h => inside (within valid _ h)
  rw [List.count_eq_zero.mpr absent,weights,PrefixCode.width,List.getElem?_eq_none
    (by rw [histogram_size];omega)]
  rfl

theorem final (valid : Ready fixedLL fixedD ts) :
    PrefixCode.width (weights ts) 285 = count258 ts := by rw [value valid,count valid]

theorem collapsed (valid : Ready fixedLL fixedD ts) :
    collapse (weights ts) = weights (sample true ts) := by
  apply List.ext_getElem
  · rw [collapse,List.length_set,List.length_take,weights,histogram_size,weights,
      histogram_size,restrict valid]
  intro i left right
  have small : i < 285 := by
    rw [collapse,List.length_set,List.length_take] at left
    omega
  have eq : PrefixCode.width (collapse (weights ts)) i =
      PrefixCode.width (weights (sample true ts)) i := by
    rw [value (fit valid true),events valid,freq small,← value valid,← value valid]
    have live : i < (weights ts).length := by
      rw [collapse,List.length_set,List.length_take] at left
      omega
    rw [collapse,PrefixCode.width,List.getElem?_set,List.length_take]
    by_cases last : i = 284
    · subst i;rw [ite_eq_left (by omega : 284 < min 285 (weights ts).length)];simp
    · simp [PrefixCode.width,small,last,Ne.symm last]
  rwa [PrefixCode.width,PrefixCode.width,List.getElem?_eq_getElem left,List.getElem?_eq_getElem right,
    Option.getD_some,Option.getD_some] at eq

def trainPrice (ws : List Nat) := PM.pathCost ws (PM.sparse ws 15)

theorem trainPrice_eq (valid : Ready fixedLL fixedD ts) :
    trainPrice (weights ts) = charge ts := by
  exact histogram_price _ (within valid)

def cheaper (ws : List Nat) :=
  decide (trainPrice (collapse ws) + 5 * PrefixCode.width ws 285 < trainPrice ws)

theorem choose_eq (valid : Ready fixedLL fixedD ts) :
    cheaper (weights ts) = mode ts := by
  rw [cheaper,collapsed valid,trainPrice_eq (fit valid true),trainPrice_eq valid,final valid,
    ← decide_by_charge]
  rfl

end RCompress.Deflate.Variant.Learn
