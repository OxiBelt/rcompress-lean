import RCompress.Experiments.RatioInputs

namespace RCompress.Zstd.Compact.Ratio
open Seq.Count

def table : Seq.Tables := ⟨FSE.Table.rle 0,FSE.Table.rle 0,FSE.Table.rle 0⟩
def phrase : Sequence := ⟨0,1,3⟩
def zeros (n : Nat) : Bytes := List.replicate n 0
def invert (r : Repeats) : Repeats := ⟨r.second,r.first,r.third⟩
def live (r : Repeats) := 0 < r.first ∧ r.first ≤ 4 ∧ 0 < r.second ∧ r.second ≤ 4
def state (r : Repeats) : Tracks := ⟨r,none,some table⟩
def ctx : Context := ⟨131072,[],.rfc⟩

theorem firstTables : Seq.Section none [phrase] (some table) [128,1,84,0,0,0,1] :=
  Seq.section_exact.mp (by decide +kernel)

theorem nextTables :
    Seq.Section (some table) [phrase] (some table) [128,1,252,1] :=
  Seq.section_exact.mp (by decide +kernel)

theorem header : Literals.Section none [] none [12,0,0] :=
  .block (h := Literals.raw 0 0) (header := [12,0,0]) (data := [])
    (by rw [← show Wire.pack (Wire.low 2 0++[true,true]++Wire.low 20 0) = [12,0,0] by decide +kernel]
        exact (Literals.BitsSpec.large (k := 0) (n := 0) (by decide) (by decide)).pack)
    rfl (.raw rfl rfl)

theorem zeros_append (m n : Nat) : zeros m++zeros n = zeros (m+n) := by
  unfold zeros
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add,List.replicate_succ,List.cons_append,ih,List.replicate_succ]

theorem zero_copy {n d : Nat} (pos : 0 < d) (cap : d ≤ n) :
    LZ.Copy (zeros n) d (zeros 3) := by
  refine ⟨pos,by simpa [zeros] using cap,?_⟩
  intro i small
  rw [zeros_append]
  simp only [zeros,List.length_replicate,List.getElem?_replicate] at small ⊢
  rw [ite_eq_left small,ite_eq_left (by omega)]

theorem match_ok {r : Repeats} {n : Nat} (ok : live r) (room : 4 ≤ n) :
    Executes ctx r (zeros n) [] [phrase] (zeros 3) (invert r) := by
  have hit : Transition r 0 1 (invert r) := resolve_iff.mp rfl
  have source := zero_copy ok.2.2.1 (Nat.le_trans ok.2.2.2 room)
  have legal : ctx.allowed ((zeros n).length+0) (invert r).first := by
    unfold live at ok
    simp [ctx,Context.allowed,zeros,invert]
    split <;> omega
  exact .next (lits := []) (pool := []) (copy := zeros 3) (rest := [])
    (by decide) rfl hit legal rfl (by simpa [ctx,invert] using source) (.last ..)

theorem begin_ok (last : Bool) :
    AllowsPart .firstByte ctx noTracks (zeros 4) (start last) (zeros 3) (state (invert initial)) :=
  .coded rfl rfl header (Or.inl firstTables) (match_ok (by unfold live;decide) (Nat.le_refl _))
    (by decide)

theorem again_ok {r : Repeats} {n : Nat} (ok : live r) (room : 4 ≤ n) (last : Bool) :
    AllowsPart .firstByte ctx (state r) (zeros n) (againBlock last) (zeros 3) (state (invert r)) :=
  .coded rfl rfl header (Or.inl nextTables) (match_ok ok room) (by decide)

theorem silent_ok (last : Bool) (h : Bytes := []) :
    AllowsPart .numeric ctx noTracks h (silent last) [] noTracks :=
  .coded (z := [128,0]) rfl rfl header (Or.inr ⟨rfl,rfl,rfl,rfl⟩)
    (.last ..) (by decide)

end RCompress.Zstd.Compact.Ratio
