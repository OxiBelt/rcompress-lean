import RCompress.Prefix.LeafBound
import RCompress.Formats.Deflate.FillerBook

namespace RCompress.Deflate.Splice.Filler
open RCompress.Deflate.Dynamic PrefixCode

/-- Only the four leaves 16, 18, 0 and 4 are present, in this order.
    Use two long zero runs and one terminal direct zero. -/
structure Shape where
  rep : Nat
  zeroRun : Nat
  zero : Nat
  four : Nat
  deriving Repr, DecidableEq

def lengths (s : Shape) := [s.rep,s.zeroRun,s.zero,s.four]

def fieldsFor (s : Shape) :=
  [s.rep,0,s.zeroRun,s.zero] ++ List.replicate 7 0 ++ [s.four]

def Complete (s : Shape) :=
  (∀ d ∈ lengths s, 0 < d) ∧ Fits (lengths s) 7 ∧ used (lengths s) 7 = 128

def pool :=
  [1,2,3].flatMap fun r =>
  [1,2,3].flatMap fun a =>
  [1,2,3].flatMap fun b =>
  [1,2,3].flatMap fun d =>
    let s := Shape.mk r a b d
    if used (lengths s) 7 = 128 then [s] else []

theorem member {s : Shape} (h : Complete s) : s ∈ pool := by
  obtain ⟨live,fit,cap⟩ := h
  have every (d) (e : d ∈ lengths s) : d ∈ [1,2,3] := by
    have hi : d < 4 := depth_limit fit cap e
    have lo := live d e
    simp;omega
  exact List.mem_flatMap.mpr ⟨_,every s.rep (by simp [lengths]),List.mem_flatMap.mpr
    ⟨_,every s.zeroRun (by simp [lengths]),List.mem_flatMap.mpr
      ⟨_,every s.zero (by simp [lengths]),List.mem_flatMap.mpr
        ⟨_,every s.four (by simp [lengths]),by rw [ite_eq_left cap];exact List.mem_cons_self⟩⟩⟩⟩

def pairs :=
  (List.range 6).flatMap fun r =>
    ((List.range 17).filter (fun d => 0 < d ∧ d+3*r ≤ 16 ∧ 16 ≤ d+6*r)).map (fun d => (r,d))

theorem available {r d : Nat} (pos : 0 < d) (lo : d+3*r ≤ 16) (hi : 16 ≤ d+6*r) :
    (r,d) ∈ pairs :=
  List.mem_flatMap.mpr ⟨r,List.mem_range.mpr (by omega),List.mem_map.mpr
    ⟨d,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨pos,lo,hi⟩⟩,rfl⟩⟩

def amount (s : Shape) (r d : Nat) :=
  14 + 2*r + 2*s.zeroRun + d*s.four + r*s.rep + s.zero

def possible (s : Shape) (e : Nat) := pairs.any fun t => amount s t.1 t.2 == 33+e

def Covers (menu : List Shape) :=
  ∀ e : Delta, ∃ s ∈ menu, Complete s ∧ possible s e.val

theorem census : pool.length = 13 ∧
    pool.all (fun s => ((List.range 3).filter (possible s)).length ≤ 1) := by decide +kernel

theorem needed {menu : List Shape} (covers : Covers menu) : 3 ≤ menu.length := by
  obtain ⟨a,x,ha,hx⟩ := covers 0
  obtain ⟨b,y,hb,hy⟩ := covers 1
  obtain ⟨c,z,hc,hz⟩ := covers 2
  have unique (s : Shape) (h : Complete s) :
      (possible s 0 → ¬ possible s 1 ∧ ¬ possible s 2) ∧
      (possible s 1 → ¬ possible s 2) := by
    have le := of_decide_eq_true (List.all_eq_true.mp census.2 _ (member h))
    rw [show List.range 3 = [0,1,2] from rfl] at le
    cases f : possible s 0 <;> cases g : possible s 1 <;> cases i : possible s 2 <;>
      simp [f,g,i] at le ⊢
  have diff : [a,b,c].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    have left := (unique a ha).1 hx
    have last := (unique b hb).2 hy
    change possible b 1 = true at hy
    change possible c 2 = true at hz
    grind
  exact diff.length_le_of_subset (by simp [List.cons_subset,x,y,z])

def row0 : Shape := ⟨1,2,3,3⟩
def row1 : Shape := ⟨1,3,2,3⟩
def many : Shape := ⟨2,3,3,1⟩
def chooseRow (e : Delta) := if e.val = 0 then row0 else if e.val = 1 then row1 else many

theorem attained : Covers [row0,row1,many] := by
  intro e
  refine ⟨chooseRow e,?_,?_,?_⟩
  · exact (show ∀ x : Delta, chooseRow x ∈ [row0,row1,many] from by decide +kernel) e
  · have c : ∀ x : Delta, (lengths (chooseRow x)).all (fun d => 0 < d) ∧
        Fits (lengths (chooseRow x)) 7 ∧ used (lengths (chooseRow x)) 7 = 128 :=
      by decide +kernel
    exact ⟨fun d mem => of_decide_eq_true (List.all_eq_true.mp (c e).1 d mem),(c e).2⟩
  · exact (show ∀ x : Delta, possible (chooseRow x) x.val from by decide +kernel) e

theorem emitted : ∀ e : Delta, fieldsFor (chooseRow e) = fields e := by decide +kernel

end RCompress.Deflate.Splice.Filler
