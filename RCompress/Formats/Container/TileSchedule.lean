import RCompress.Formats.Container.PaddingMinimum

namespace RCompress.Container.Tiles.Blocks

def size (t : Tile) := span [t]

theorem limits (t : Tile) : 0 < size t ∧ size t ≤ 4 := by
  rcases t with _|h <;> simp [size,span]

theorem width (t : Tile) (ts : Word) : span (t::ts) = size t + span ts := by
  cases t <;> simp [span,size,Nat.add_comm]

structure Cursor where
  blocks : Nat
  used : Nat
  deriving Repr, BEq

def step (cap : Nat) (c : Cursor) (t : Tile) : Cursor :=
  if c.used+size t ≤ cap then ⟨c.blocks,c.used+size t⟩ else ⟨c.blocks+1,size t⟩

def start (cap : Nat) : Cursor := ⟨0,cap⟩
def scan (cap : Nat) (ts : Word) := ts.foldl (step cap) (start cap)

def Leads (a b : Cursor) :=
  a.blocks < b.blocks ∨ (a.blocks = b.blocks ∧ a.used ≤ b.used)

theorem monotone {a b : Cursor} (ok : Leads a b) (cap : Nat) (t : Tile) :
    Leads (step cap a t) (step cap b t) := by
  rw [step,step]
  unfold Leads at *
  split <;> split <;> simp only <;> omega

theorem stays {a b : Cursor} (ok : Leads a b) (cap : Nat) (ts : Word) :
    Leads (ts.foldl (step cap) a) (ts.foldl (step cap) b) := by
  induction ts generalizing a b with
  | nil => exact ok
  | cons t ts ih => exact ih (monotone ok cap t)

theorem fill {cap : Nat} (a : Cursor) {ts : Word} (ok : a.used + span ts ≤ cap) :
    ts.foldl (step cap) a = ⟨a.blocks,a.used+span ts⟩ := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih =>
    rw [width] at ok ⊢
    rw [List.foldl_cons,step,ite_eq_left (by omega),ih ⟨a.blocks,a.used+size t⟩ (by simp only;omega)]
    simp only [Nat.add_assoc]

theorem lower {cap : Nat} (a : Cursor) (groups : List Word)
    (ok : ∀ g ∈ groups, span g ≤ cap) :
    (groups.flatten.foldl (step cap) a).blocks ≤ a.blocks+groups.length := by
  induction groups generalizing a with
  | nil => exact Nat.le_refl _
  | cons g rest ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    let b : Cursor := ⟨a.blocks+1,0⟩
    have h : Leads a b := .inl (Nat.lt_succ_self _)
    have le := stays h cap g
    rw [fill b (by simp [b,head])] at le
    rw [List.flatten_cons,List.foldl_append,List.length_cons]
    have later := ih (g.foldl (step cap) a) tail
    simp only [Leads,b] at le
    omega

theorem minimum {cap : Nat} {ts : Word} {groups : List Word} (ok : ∀ g ∈ groups, span g ≤ cap)
    (flat : groups.flatten = ts) : (scan cap ts).blocks ≤ groups.length := by
  subst ts
  simpa [start,scan] using lower (start cap) groups ok

end RCompress.Container.Tiles.Blocks

namespace RCompress.Container.Tiles.Blocks

def go (cap : Nat) (rev : Word) (used : Nat) : Word → List Word
  | [] => [rev.reverse]
  | t::ts =>
    if used+size t ≤ cap then go cap (t::rev) (used+size t) ts
    else rev.reverse :: go cap [t] (size t) ts

def pack (cap : Nat) : Word → List Word
  | [] => []
  | t::ts => go cap [t] (size t) ts

theorem flat (cap : Nat) (rev : Word) (used : Nat) (ts : Word) :
    (go cap rev used ts).flatten = rev.reverse ++ ts := by
  induction ts generalizing rev used with
  | nil => simp [go]
  | cons t ts ih =>
    rw [go]
    split <;> simp [ih]

theorem lossless (cap : Nat) (ts : Word) : (pack cap ts).flatten = ts := by
  cases ts with
  | nil => rfl
  | cons t ts => rw [pack,flat];rfl

theorem groups {cap : Nat} (budget : 4 ≤ cap) (rev : Word) (used : Nat) (ts : Word)
    (eq : used = span rev) (pos : 0 < used) (le : used ≤ cap) :
    ∀ g ∈ go cap rev used ts, 0 < span g ∧ span g ≤ cap := by
  induction ts generalizing rev used with
  | nil =>
    rw [go,List.forall_mem_singleton,span_reverse,← eq]
    exact ⟨pos,le⟩
  | cons t ts ih =>
    have h := limits t
    rw [go]
    split
    next yes => exact ih _ _ (by rw [width];omega) (by omega) yes
    next =>
      rw [List.forall_mem_cons,span_reverse,← eq]
      exact ⟨⟨pos,le⟩, ih [t] _ rfl h.1 (by omega)⟩

theorem admissible {cap : Nat} (budget : 4 ≤ cap) (ts : Word) :
    ∀ g ∈ pack cap ts, 0 < span g ∧ span g ≤ cap := by
  cases ts with
  | nil => simp [pack]
  | cons t ts => exact groups budget _ _ _ rfl (limits t).1 (Nat.le_trans (limits t).2 budget)

theorem matches_scan (cap : Nat) (rev : Word) (used : Nat) (ts : Word) (n : Nat) :
    (ts.foldl (step cap) ⟨n+1,used⟩).blocks = n+(go cap rev used ts).length := by
  induction ts generalizing rev used n with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldl_cons,step,go]
    split
    · exact ih _ _ _
    · rw [ih [t] _ (n+1),List.length_cons];omega

theorem optimal (cap : Nat) (ts : Word) :
    (pack cap ts).length = (scan cap ts).blocks := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    have h := (limits t).1
    rw [scan,start,List.foldl_cons,step,ite_eq_right (by simp only;omega),pack]
    exact (Nat.zero_add _).symm.trans (matches_scan cap [t] (size t) ts 0).symm

end RCompress.Container.Tiles.Blocks

namespace RCompress.Container.Tiles.Blocks

theorem filled (cap : Nat) (rev : Word) (used : Nat) (ts : Word) (pos : 0 < used) :
    let n := (go cap rev used ts).length
    0 < n ∧ (n-1)*(cap-3)+1 ≤ used+span ts := by
  induction ts generalizing rev used with
  | nil => simp [go,span];omega
  | cons t ts ih =>
    have price := limits t
    rw [go,width]
    split
    · have bound := ih (t::rev) (used+size t) (by omega)
      simpa only [Nat.add_assoc] using bound
    next big =>
      have ⟨live,charge⟩ := ih [t] (size t) price.1
      dsimp only
      rw [List.length_cons,Nat.add_sub_cancel]
      refine ⟨Nat.succ_pos _,?_⟩
      have factor : (go cap [t] (size t) ts).length*(cap-3) =
          ((go cap [t] (size t) ts).length-1)*(cap-3)+(cap-3) := by
        rw [Nat.sub_mul,Nat.one_mul]
        have h := Nat.mul_le_mul_right (cap-3) live
        rw [Nat.one_mul] at h
        omega
      omega

theorem upper (cap : Nat) (ts : Word) :
    (pack cap ts).length ≤ 1 ∨
      ((pack cap ts).length-1)*(cap-3)+1 ≤ span ts := by
  cases ts with
  | nil => exact .inl (by simp [pack])
  | cons t ts =>
    right
    rw [pack,width]
    exact (filled cap [t] _ ts (limits t).1).2

theorem increasing {small large : Nat} (lo : 4 ≤ small) (hi : small ≤ large) (ts : Word) :
    (pack large ts).length ≤ (pack small ts).length := by
  rw [optimal]
  exact minimum (fun x mem => Nat.le_trans (admissible lo ts x mem).2 hi) (lossless ..)

theorem ceiling {cap : Nat} (lo : 4 ≤ cap) (ts : Word) :
    (pack cap ts).length ≤ (span ts + (cap-3)-1)/(cap-3) := by
  have pos : 0 < cap-3 := by omega
  rw [Nat.le_div_iff_mul_le pos]
  cases ts with
  | nil => simp [pack]
  | cons t ts =>
    have h := (filled cap [t] (size t) ts (limits t).1).2
    rw [Nat.sub_mul,Nat.one_mul] at h
    rw [pack,width];omega

end RCompress.Container.Tiles.Blocks
