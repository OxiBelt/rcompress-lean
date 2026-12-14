import RCompress.Algorithms.JoinFront
import RCompress.Oracle.JoinCatalogue

namespace RCompress.Deflate.Splice.Align

abbrev Rows := Vector (List Quote) 8

def lastRows : Rows := Vector.ofFn fun p => [halt p]

def children (rows : Rows) (x : Feature) (p : Phase) :=
  (menu p.val).flatMap fun a =>
    let leg := advance x p a
    offer x p a rows[leg.toPhase.val]

def layer (x : Feature) (rows : Rows) : Rows :=
  Vector.ofFn fun p => trim (children rows x p)

def solve (xs : List Feature) : Rows := xs.foldr layer lastRows

def routes (xs : List Chunk) (p : Nat := 0) :=
  (solve (xs.map prepare))[(residue p).val]

structure Accurate (rows : Rows) (xs : List Feature) : Prop where
  covers : ∀ p : Phase, Covers rows[p.val] (catalogue p xs)
  apart : ∀ p : Phase, rows[p.val].Pairwise Apart

theorem base : Accurate lastRows [] := by
  constructor
  · intro p
    rw [lastRows,Vector.getElem_ofFn,catalogue];exact .self _
  · intro p
    rw [lastRows,Vector.getElem_ofFn];simp

theorem frontier {rows : Rows} {xs : List Feature} (accurate : Accurate rows xs)
    (x : Feature) (p : Phase) : Covers (children rows x p) (catalogue p (x::xs)) := by
  rw [catalogue,children]
  constructor
  · intro u member
    obtain ⟨a,valid,seen⟩ := List.mem_flatMap.mp member
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp seen
    have h := accurate.covers (advance x p a).toPhase
    exact List.mem_flatMap.mpr ⟨a,valid,List.mem_map.mpr ⟨v,h.sub mem,rfl⟩⟩
  · intro u member
    obtain ⟨a,valid,seen⟩ := List.mem_flatMap.mp member
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp seen
    obtain ⟨w,hit,cheaper⟩ := (accurate.covers (advance x p a).toPhase).all v mem
    exact ⟨_,List.mem_flatMap.mpr ⟨a,valid,List.mem_map.mpr ⟨w,hit,rfl⟩⟩,cheaper.add _⟩

theorem accurate (xs : List Feature) : Accurate (solve xs) xs := by
  induction xs with
  | nil => exact base
  | cons x xs ih =>
    constructor <;> intro p <;> rw [solve,List.foldr_cons,← solve,layer,Vector.getElem_ofFn]
    · exact (completeTrim _).1.trans (frontier ih x p)
    · exact (completeTrim _).2

end RCompress.Deflate.Splice.Align
