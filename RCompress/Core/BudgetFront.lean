import RCompress.Core.BudgetSweep

namespace RCompress.SeriesCost.Events

def top (s : Summary) := s.low + 1 + (s.events.map Drop.peak).sum

def sweep (s : Summary) := walk s.low s.base (top s) (arrange s)
def frontier {α : Type} (price : α → Bill) (rows : List (List α)) :=
  ((build price rows).map sweep).getD []

variable {s : Summary} {c : Bill}

theorem below (s : Summary) : s.low < top s ∧ ∀ e ∈ s.events, e.peak < top s := by
  have single (es : List Drop) : ∀ e ∈ es, e.peak ≤ (es.map Drop.peak).sum := by
    induction es with
    | nil => simp
    | cons d ds ih =>
      intro e mem
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp mem with rfl|next
      · omega
      · have := ih _ next; omega
  unfold top
  exact ⟨by omega,fun e h => by have := single _ _ h; omega⟩

theorem sweep_exact : c ∈ sweep s ↔ Point s c := by
  obtain ⟨room,bound⟩ := below s
  rw [sweep,sweep_iff (descending s) (positive s) room
    (fun e h => Nat.le_of_lt (bound e (mem.mp h).1)),equivalent]
  constructor
  · exact And.left
  · intro yes
    refine ⟨yes,?_⟩
    rcases yes.2.2 with eq|⟨e,hit,peak,_⟩
    · rwa [eq]
    · rw [← peak]; exact bound _ hit

theorem strict_order {es : List Drop} {m : Nat} (desc : Ordered es)
    (pos : Positive m es) (base stop : Nat) :
    (walk m base stop es).Pairwise (fun a b => b.peak < a.peak) := by
  induction es generalizing base stop with
  | nil => simp [walk]
  | cons e es ih =>
    obtain ⟨hi,order⟩ := List.pairwise_cons.mp desc
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp pos
    simp only [walk]
    split
    · exact List.pairwise_cons.mpr ⟨fun c mem => ((sweep_iff order tail head.1 hi).mp mem).2,
        ih order tail _ _⟩
    · exact ih order tail _ _

variable {α : Type} {price : α → Bill} {rows : List (List α)}

theorem exact (short : ∀ xs ∈ rows, xs.length ≤ 2) :
    c ∈ frontier price rows ↔ Efficient price rows c := by
  rw [frontier]
  cases got : build price rows with
  | none =>
    simp only [Option.map_none,Option.getD_none,List.not_mem_nil,false_iff]
    rintro ⟨⟨xs,used,_⟩,_⟩
    obtain ⟨_,h⟩ := complete (price := price) short used
    rw [got] at h
    contradiction
  | some s =>
    exact sweep_exact.trans (characterize (valid got)).symm

theorem bounds (price : α → Bill) (rows : List (List α)) :
    (frontier price rows).length ≤ rows.length + 1 ∧
    (frontier price rows).Pairwise (fun a b => b.peak < a.peak) := by
  rw [frontier]
  cases got : build price rows with
  | none => exact ⟨Nat.zero_le _,List.Pairwise.nil⟩
  | some s =>
    have le := Nat.le_trans (size s) (valid got).bound
    exact ⟨Nat.le_trans (length ..) (by omega),strict_order (descending s) (positive s) _ _⟩

end RCompress.SeriesCost.Events
