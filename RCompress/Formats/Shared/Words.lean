import RCompress.Core.Serialization
import RCompress.Core.Varint
import RCompress.Formats.Brotli.Stream

namespace RCompress.Shared
open Wire ByteGrammar Brotli

structure Words where
  widths : Bytes
  data : Bytes
  deriving Repr, BEq, DecidableEq

namespace Words

def sizes (ws : Bytes) := [0,0,0,0] ++ ws.map UInt8.toNat

def expand (w : Words) : WordList := ⟨sizes w.widths,w.data.toArray⟩

def Valid (w : Words) :=
  w.widths.length = 28 ∧ (∀ v ∈ w.widths, v.toNat ≤ 15) ∧
  w.data.length = offset (sizes w.widths) 32

def put (w : Words) := w.widths ++ w.data

def parser : ByteGrammar Words := do
  let widths ← take 28
  if widths.all (fun v => v.toNat ≤ 15) then
    let data ← take (offset (sizes widths) 32)
    return ⟨widths,data⟩
  else reject

theorem canonical : Canonical parser Valid put := by
  intro w xs
  rw [parser,bind_iff]
  constructor
  · rintro ⟨widths,_,_,⟨len,rfl⟩,more,rfl⟩
    split at more
    next lim =>
      obtain ⟨data,⟨size,rfl⟩,rfl⟩ := bind_pure.mp more
      exact ⟨⟨len,fun b hb => of_decide_eq_true (List.all_eq_true.mp lim b hb),size⟩,rfl⟩
    next => contradiction
  · rcases w with ⟨widths,data⟩
    rintro ⟨⟨len,ok,size⟩,rfl⟩
    refine ⟨widths,widths,data,⟨len,rfl⟩,?_,rfl⟩
    have lim : widths.all (fun v => v.toNat ≤ 15) = true :=
      List.all_eq_true.mpr fun b hb => decide_eq_true (ok _ hb)
    simp only [lim,↓reduceIte]
    exact bind_pure.mpr ⟨data,⟨size,rfl⟩,rfl⟩

theorem valid {w : Words} (ok : w.Valid) : w.expand.Valid := by
  simp [WordList.Valid,expand,sizes,ok.1,ok.2.2]

theorem extent {w : Words} (ok : w.Valid) : w.data.length ≤ 16056320 := by
  let bound := sizes (List.replicate 28 15)
  have pop (j : Nat) (lt : j < 32) : population (sizes w.widths) j ≤ population bound j := by
    by_cases small : j < 4
    · have top : j < ([0,0,0,0] : List Nat).length := small
      simp only [bound,sizes,population,List.getElem?_append_left top]
      exact Nat.le_refl _
    · have valid : j-4 < w.widths.length := by rw [ok.1];omega
      have upper := ok.2.1 w.widths[j-4] (List.getElem_mem _)
      have h : 4 ≤ j := by omega
      simp only [population,bound,sizes,List.getElem?_append_right (show
        ([0,0,0,0] : List Nat).length ≤ j from h)]
      simp only [List.length_cons,List.length_nil, List.getElem?_map,List.getElem?_replicate]
      simp [show j-4 < 28 by omega,valid]
      split
      · omega
      · exact Nat.pow_le_pow_right (by decide : 0 < 2) upper
  have off (i : Nat) (le : i ≤ 32) : offset (sizes w.widths) i ≤ offset bound i := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      rw [offset,offset]
      exact Nat.add_le_add (ih (by omega)) (Nat.mul_le_mul_left _ (pop _ le))
  rw [ok.2.2]
  exact Nat.le_trans (off _ (Nat.le_refl _)) (by unfold bound;decide +kernel)

end Words
end RCompress.Shared
