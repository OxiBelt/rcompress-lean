import RCompress.Algorithms.RecentSlots

namespace RCompress.Brotli.Encode.Cache

/-- Number of optional pushes of each of the three most recent
    distinct runs, saturated just beyond its remaining influence. -/
structure Shape where
  newest : Fin 4
  prior : Fin 3
  older : Fin 2
  deriving Repr, Inhabited, DecidableEq, BEq

def empty : Shape := ⟨0,0,0⟩

def Shape.tick (s : Shape) (same : Bool) : Shape :=
  if same then {s with newest := ⟨min 3 (s.newest.val+1),by omega⟩}
  else ⟨0,⟨min 2 s.newest.val,by omega⟩,⟨min 1 s.prior.val,by omega⟩⟩

def Shape.enabled (s : Shape) (i : Slot) : Bool :=
  match i.val with
  | 0 => s.newest.val ≥ 3
  | 1 => s.newest.val ≥ 2
  | 2 => s.newest.val ≥ 1 && s.prior.val ≥ 1
  | 3 => s.newest.val ≥ 1
  | 4 => s.prior.val ≥ 2
  | 5 => s.prior.val ≥ 1
  | 6 => s.older.val ≥ 1
  | _ => true

def Shape.slots (s : Shape) := (List.finRange 8).filter s.enabled

def Shape.rank (s : Shape) : Fin 24 :=
  ⟨s.newest.val*6+s.prior.val*2+s.older.val,by omega⟩

def shape (i : Fin 24) : Shape :=
  ⟨⟨i.val/6,by omega⟩,⟨i.val/2%3,by omega⟩,⟨i.val%2,by omega⟩⟩

theorem rank_shape (i : Fin 24) : (shape i).rank = i := by
  apply Fin.ext
  simp only [Shape.rank,shape];omega

theorem shape_rank (s : Shape) : shape s.rank = s := by
  cases s
  simp only [Shape.rank,shape,Shape.mk.injEq,Fin.ext_iff]
  omega

def stepIndex (same : Bool) (i : Slot) : Slot :=
  ⟨(if same then 0 else 4)+i.val/2,by split <;> omega⟩

theorem transition (s : Shape) (same : Bool) (j : Slot) :
    (s.tick same).enabled j ↔
    (same ∧ s.enabled j) ∨ ∃ i : Slot, s.enabled i ∧ stepIndex same i = j := by
  have all : ∀ k : Fin 24, ∀ b : Bool, ∀ j : Fin 8,
      ((shape k).tick b).enabled j =
        ((b && (shape k).enabled j) ||
        (List.finRange 8).any fun i => (shape k).enabled i && stepIndex b i == j) := by
    decide +kernel
  have eq := all s.rank same j
  rw [shape_rank] at eq
  simp [eq]

theorem distinguishes {s t : Shape} (same : ∀ i, s.enabled i = t.enabled i) : s = t := by
  have all : ∀ x y : Fin 24, (∀ i : Fin 8, (shape x).enabled i = (shape y).enabled i) → x = y := by
    decide +kernel
  have eq := all s.rank t.rank (by simpa only [shape_rank] using same)
  simpa only [shape_rank] using congrArg shape eq

end RCompress.Brotli.Encode.Cache
