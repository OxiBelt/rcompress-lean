import RCompress.Prefix.Synthesis

/-! Exhaustively enumerate normalized prefix layouts before filtering
    their total size. Leaf and empty subtrees need no dispatch operation. -/
namespace RCompress.PrefixCode

def Normal : Tree → Plan → Prop
  | .node l r, .fork a b => Normal l a ∧ Normal r b
  | .node .., .jump _ => True
  | _, .scalar => True
  | _, _ => False

def layouts (b : Nat) : Tree → List Plan
  | .empty | .leaf _ => [.scalar]
  | .node l r =>
    .scalar :: ((List.range (b.log2 + 1)).map Plan.jump ++
      (layouts b l).flatMap fun p => (layouts b r).map (Plan.fork p))

def feasible (b : Nat) (t : Tree) :=
  (layouts b t).filter fun p => decide (p.slots ≤ b)

variable {b : Nat} {t : Tree} {p : Plan}

theorem layout_normal (mem : p ∈ layouts b t) : Normal t p := by
  induction t generalizing p with
  | empty | leaf => simp [layouts] at mem; subst p; trivial
  | node l r ihl ihr =>
    rw [layouts,List.mem_cons,List.mem_append] at mem
    rcases mem with rfl | jump | fork
    · trivial
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp jump
      trivial
    · obtain ⟨_,x,tail⟩ := List.mem_flatMap.mp fork
      obtain ⟨_,y,rfl⟩ := List.mem_map.mp tail
      exact ⟨ihl x,ihr y⟩

theorem layout_complete (normal : Normal t p) (le : p.slots ≤ b) : p ∈ layouts b t := by
  induction t generalizing p with
  | empty | leaf => cases p <;> simp_all [Normal,layouts]
  | node l r ihl ihr =>
    rw [layouts,List.mem_cons,List.mem_append]
    cases p with
    | scalar => exact .inl rfl
    | jump k =>
      rw [Plan.slots] at le
      have width := (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) le))).mpr le
      exact .inr (.inl (List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le width),rfl⟩))
    | fork a d =>
      rw [Plan.slots] at le
      exact .inr (.inr (List.mem_flatMap.mpr
        ⟨_,ihl normal.1 (by omega),List.mem_map.mpr ⟨_,ihr normal.2 (by omega),rfl⟩⟩))

theorem feasible_iff : p ∈ feasible b t ↔ Normal t p ∧ p.slots ≤ b := by
  rw [feasible,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => ⟨layout_normal h.1,h.2⟩,fun h => ⟨layout_complete h.1 h.2,h.2⟩⟩

end RCompress.PrefixCode
