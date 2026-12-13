import RCompress.Algorithms.ZstdStagedTable

namespace RCompress.Zstd.Quotient

theorem Label.le.antisymm {a b : Label} (one : a.le b) (two : b.le a) : a = b := by
  obtain ⟨⟨l,m⟩,n⟩ := a
  obtain ⟨⟨p,q⟩,r⟩ := b
  simp only [Label.le,gap,FSE.penalty,Label.mk.injEq,Class.mk.injEq] at one two ⊢
  repeat' first | omega | split at one | split at two

end RCompress.Zstd.Quotient

namespace RCompress.Zstd.BitPath.Stage
open RCompress.Zstd.Quotient LZ

abbrev Independent (xs : List Entry) := Frontier.Minimal Entry.label xs
def Clean (t : BitPath.Table) := ∀ i, Independent (view t i)

variable {a b : List Entry} {x y : Entry} {g : Graph} {limit i p : Nat}

theorem distinct (ok : Independent a) (first : x ∈ a) (second : y ∈ a)
    (le : x.label.le y.label) : x = y := by
  induction a with
  | nil => contradiction
  | cons z zs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ok
    rcases List.mem_cons.mp first with rfl | hx <;>
      rcases List.mem_cons.mp second with rfl | hy
    · rfl
    · exact False.elim ((head _ hy).1 le)
    · exact False.elim ((head _ hx).2 le)
    · exact ih tail hx hy

theorem nodup (ok : Independent a) : (a.map Entry.label).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp _ ok
  intro u v sep same
  exact sep.1 (same ▸ Label.le.refl _)

theorem subset (left : Row g limit i p a) (right : Row g limit i p b)
    (minimal : Independent a) : a.map Entry.label ⊆ b.map Entry.label := by
  intro l mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  have source := left.sound x hx
  obtain ⟨y,hy,le⟩ := right.covers _ source.path
  have dest := right.sound y hy
  obtain ⟨z,hz,rev⟩ := left.covers _ dest.path
  rw [← source.exact] at le
  rw [← dest.exact] at rev
  have eq := distinct minimal hz hx (rev.trans le)
  subst z
  exact List.mem_map.mpr ⟨y,hy,le.antisymm rev⟩

theorem lengths (left : Row g limit i p a) (right : Row g limit i p b)
    (lm : Independent a) (rm : Independent b) : a.length = b.length := by
  have lo := List.Nodup.length_le_of_subset (nodup lm) (subset left right lm)
  have hi := List.Nodup.length_le_of_subset (nodup rm) (subset right left rm)
  simpa using Nat.le_antisymm lo hi

theorem empty_clean (n : Nat) : Clean (Array.replicate n []) := by
  intro j
  by_cases yes : j < n <;> simp [view,yes,Independent,Frontier.Minimal]

theorem store_clean {t : BitPath.Table} (old : Clean t) (j : Nat) (ok : Independent a) :
    Clean (t.setIfInBounds j a) := by
  intro i
  by_cases same : j = i
  · subst i
    by_cases live : j < t.size
    · simpa [view,live] using ok
    · simp [view,live,Independent,Frontier.Minimal]
  · have eq : view (t.setIfInBounds j a) i = view t i := by simp [view,same]
    rw [eq]
    exact old i

theorem solve_minimal (g : Graph) (bank : Ranges) (rows : Rows) (i p n : Nat) :
    Independent (solve g bank rows i p n) := by
  cases n <;> rw [solve] <;> split
  · exact (Frontier.pruned ..).apart
  · exact List.Pairwise.nil
  · exact (Frontier.pruned ..).apart
  · exact List.Pairwise.nil

theorem expand_minimal (g : Graph) (book : Book) (i p n : Nat) :
    Independent (expand g book i p n) := by
  cases n <;> rw [expand] <;> split
  · exact (Frontier.pruned ..).apart
  · exact List.Pairwise.nil
  · exact (Frontier.pruned ..).apart
  · exact List.Pairwise.nil

theorem build_clean (g : Graph) (limit : Nat) : Clean (build g limit) := by
  have loop (t : BitPath.Table) (n : Nat) (ok : Clean t) :
      Clean (fill g (cache g) limit t n) := by
    induction n generalizing t with
    | zero => exact ok
    | succ n ih => rw [fill];exact ih _ (store_clean ok n (solve_minimal ..))
  exact loop _ _ (empty_clean _)

theorem compute_clean (g : Graph) (limit : Nat) : Clean (compute g limit).rows := by
  have loop (t : Tables) (n : Nat) (ok : Clean t.rows) :
      Clean (descend g (cache g) limit t n).rows := by
    induction n generalizing t with
    | zero => exact ok
    | succ n ih => rw [descend];exact ih _ (store_clean ok n (expand_minimal ..))
  exact loop _ _ (empty_clean _)

theorem row_equivalent (ready : Live g) (limit : Nat) (inside : i ≤ g.input.size) :
    let a := view (build g limit) i
    let b := view (compute g limit).rows i
    a.length = b.length ∧ ∀ l, l ∈ a.map Entry.label ↔ l ∈ b.map Entry.label := by
  have left := (built ready limit).2.1 i (Nat.zero_le _) inside
  have right := (computed ready limit).complete.2.1 i (Nat.zero_le _) inside
  have one := build_clean g limit i
  have two := compute_clean g limit i
  exact ⟨lengths left right one two,fun _ =>
    ⟨fun h => subset left right one h,fun h => subset right left two h⟩⟩

end RCompress.Zstd.BitPath.Stage
