import RCompress.Formats.Container.TileBlockCodec

namespace RCompress.Container.Tiles.Blocks

def previous (cap : Nat) : Rule
  | (t::_)::_ => cap+1-size t
  | _ => 1

theorem smallest {cap : Nat} (ok : 4 ≤ cap) (gs : List Word) : 1 ≤ previous cap gs := by
  rcases gs with _|⟨_|⟨t,x⟩,gs⟩
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  · have := limits t;rw [previous];omega

theorem starts {cap : Nat} (ok : 4 ≤ cap) (t : Tile) (ts : Word) :
    previous cap (go cap [t] (size t) ts) = cap+1-size t := by
  have eq := flat cap [t] (size t) ts
  have good := groups ok [t] (size t) ts rfl (limits t).1 (Nat.le_trans (limits t).2 ok)
  generalize go cap [t] (size t) ts = gs at *
  rcases gs with _|⟨_|⟨u,g⟩,gs⟩
  · contradiction
  · have h := (List.forall_mem_cons.mp good).1.1
    exact False.elim (Nat.lt_irrefl 0 h)
  · simp only [List.flatten_cons,List.cons_append,List.reverse_singleton,
      List.cons.injEq] at eq
    rw [previous,eq.1]

theorem admissible_go {cap : Nat} (ok : 4 ≤ cap) (rev : Word) (used : Nat)
    (ts : Word) (eq : used = span rev) (pos : 0 < used) (bound : used ≤ cap) :
    Valid (previous cap) cap (go cap rev used ts) := by
  induction ts generalizing rev used with
  | nil =>
    rw [go,Valid,Range.Legal,span_reverse,show previous cap [] = 1 from rfl]
    exact ⟨⟨by omega,by omega⟩,trivial⟩
  | cons t ts ih =>
    have sizeOk := limits t
    rw [go]
    split
    next fits => exact ih _ _ (by rw [width];omega) (by omega) fits
    next big =>
      rw [Valid,Range.Legal,span_reverse,starts ok]
      exact ⟨⟨by omega,by omega⟩,ih [t] _ rfl sizeOk.1 (by omega)⟩

theorem admitted {cap : Nat} (ok : 4 ≤ cap) (ts : Word) :
    Valid (previous cap) cap (pack cap ts) := by
  cases ts with
  | nil => trivial
  | cons t ts =>
    exact admissible_go ok [t] _ ts rfl (limits t).1 (Nat.le_trans (limits t).2 ok)

end RCompress.Container.Tiles.Blocks

namespace RCompress.Container.Tiles.Blocks

theorem absorb {cap used : Nat} (rev : Word) (pre tail : Word)
    (room : used+span pre ≤ cap) :
    go cap rev used (pre++tail) = go cap (pre.reverse++rev) (used+span pre) tail := by
  induction pre generalizing rev used with
  | nil => rfl
  | cons t pre ih =>
    rw [width] at room ⊢
    rw [List.cons_append,go,ite_eq_left (by omega),ih _ (by omega),
      List.reverse_cons,List.append_assoc,List.singleton_append,Nat.add_assoc]

theorem view {cap : Nat} (ok : 4 ≤ cap) {ts : Word} (live : ts ≠ []) :
    pack cap ts = go cap [] 0 ts := by
  cases ts with
  | nil => contradiction
  | cons t ts =>
    have h := limits t
    rw [pack,go,ite_eq_left (by omega),Nat.zero_add]

theorem fixed_of_previous {cap : Nat} (ok : 4 ≤ cap) {gs : List Word}
    (valid : Valid (previous cap) cap gs) : Valid fixed cap gs := by
  induction gs with
  | nil => trivial
  | cons x xs ih =>
    have lo := smallest ok xs
    exact ⟨⟨Nat.le_trans lo valid.1.1,valid.1.2⟩,ih valid.2⟩

theorem maximum_prefix {cap : Nat} (ok : 4 ≤ cap) {gs : List Word}
    (valid : Valid (previous cap) cap gs) : pack cap gs.flatten = gs := by
  induction gs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨⟨lo,hi⟩,rest⟩ := valid
    have pos := Nat.le_trans (smallest ok xs) lo
    have nonempty : (x++xs.flatten) ≠ [] := by
      intro nil;have eq := (List.append_eq_nil_iff.mp nil).1
      rw [eq] at pos;exact Nat.lt_irrefl 0 pos
    rw [List.flatten_cons,view ok nonempty,absorb _ _ _ (by omega),List.append_nil,Nat.zero_add]
    rcases xs with _|⟨_|⟨t,ts⟩,xs⟩
    · rw [List.flatten_nil,go,List.reverse_reverse]
    · have bad := Nat.le_trans (smallest ok xs) rest.1.1
      exact False.elim (Nat.lt_irrefl 0 bad)
    · rw [previous] at lo
      rw [List.flatten_cons,List.cons_append,go,ite_eq_right (by omega),List.reverse_reverse]
      have h := ih rest
      rw [List.flatten_cons,List.cons_append,pack] at h
      rw [h]

theorem criterion {cap : Nat} (ok : 4 ≤ cap) (gs : List Word) :
    Valid (previous cap) cap gs ↔ pack cap gs.flatten = gs :=
  ⟨maximum_prefix ok,fun h => h ▸ admitted ok gs.flatten⟩

end RCompress.Container.Tiles.Blocks

namespace RCompress.Container.Tiles.Blocks
open Wire

def encode (cap : Nat) (ts : Word) := emit (previous cap) cap (pack cap ts)

theorem never_more {cap : Nat} (ok : 4 ≤ cap) (gs : List Word) :
    (emit (previous cap) cap gs).length ≤ (emit fixed cap gs).length := by
  induction gs with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    rw [emit,emit,List.length_append,List.length_append,Range.send,Range.send,
      low_length,low_length]
    exact Nat.add_le_add ih (Range.cheaper (smallest ok gs) cap)

theorem cheaper {cap : Nat} (ok : 4 ≤ cap) (ts : Word) {gs : List Word}
    (legal : Valid fixed cap gs) (cover : gs.flatten = ts) :
    (encode cap ts).length ≤ (emit fixed cap gs).length :=
  Nat.le_trans (never_more ok _) (fixed_minimum ts legal cover)

theorem compact_iff {cap : Nat} (ok : 4 ≤ cap) (k : Nat) (bs tail : Bits) (ts : Word) :
    load (previous cap) cap k bs = some (ts,tail) ↔
    k = (scan cap ts).blocks ∧ bs = encode cap ts ++ tail := by
  constructor
  · intro hit
    obtain ⟨⟨gs,rest⟩,got,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    obtain ⟨yes,count,bits⟩ := Blocks.exact.mp got
    rw [← optimal,encode,maximum_prefix ok yes,count]
    exact ⟨rfl,bits⟩
  · rintro ⟨rfl,rfl⟩
    rw [load,encode,← optimal,inverse (admitted ok ts)]
    simp [lossless]

end RCompress.Container.Tiles.Blocks
