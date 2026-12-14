import RCompress.Formats.Zstd.ChainNeed

namespace RCompress.Zstd.Projection

/-- Compare both the block field and payload length. A size-zero
    RLE block still has a payload byte. -/
def outer (b : Block) : Nat := max b.size (Block.extent b.kind b.size)

def width : List Block → Nat
  | [] => 0
  | b :: bs => max (outer b) (width bs)

variable {c d : Context} {h out data : Bytes} {bs : List Block} {s t : Tracks}
  {x : Result} {w v : Nat} {b : Block}

theorem shape (good : Block.Shape w b data) :
    Block.Shape v b data ↔ outer b ≤ v := by
  obtain ⟨⟨kind,size,eq,len⟩,rfl⟩ := Block.shape_iff.mp good
  rw [Block.shape_iff]
  simp only [Block.Valid,blockLimit,outer,eq] at *
  grind

theorem wire (good : BlockStream w bs data) :
    BlockStream v bs data ↔ width bs ≤ v := by
  induction good with
  | @last b bits x final =>
    simp only [width]
    constructor
    · intro e
      cases e with
      | last y _ => have := (shape x).mp y; omega
      | more _ _ bad => cases bad
    · intro le
      exact .last ((shape x).mpr (by omega)) final
  | @more b bits bs rest x more tail ih =>
    simp only [width]
    constructor
    · intro e
      generalize eq : bits ++ rest = bytes at e
      cases e with
      | last _ final => simp [more] at final
      | @more _ head _ body y _ following =>
        have same : bits = head := (Block.shape_iff.mp x).2.trans (Block.shape_iff.mp y).2.symm
        subst head
        have eq' := List.append_cancel_left eq
        subst body
        have := (shape x).mp y
        have := ih.mp following
        omega
    · intro le
      exact .more ((shape x).mpr (by omega)) more (ih.mpr (by omega))

def extend (w : Nat) (x : Result) : Result :=
  { x with need := (Need.fixed w).join x.need }

def walk (p : Nat) (acc : Result) (w : Nat) : List Block → Option Result
  | [] => some (extend w acc)
  | b :: bs =>
    match one acc.next (p+acc.count) b with
    | none => none
    | some x => walk p (add acc x) (max w (outer b)) bs

theorem walk_eq (p : Nat) (acc : Result) (w : Nat) (bs : List Block) :
    walk p acc w bs = (fold p acc bs).map (extend (max w (width bs))) := by
  induction bs generalizing acc w with
  | nil => simp [walk,fold,width]
  | cons b bs ih =>
    rw [walk,fold,width]
    cases one acc.next (p+acc.count) b with
    | none => rfl
    | some => simp [ih,Nat.max_assoc]

def scan (s : Tracks) (p : Nat) (bs : List Block) := walk p ⟨.zero,0,view s⟩ 0 bs

theorem scan_eq (s : Tracks) (p : Nat) (bs : List Block) :
    scan s p bs = (analyze (view s) p bs).map (extend (width bs)) := by
  simp only [scan,walk_eq,fold_eq,Nat.zero_max,Nat.add_zero]
  cases analyze (view s) p bs <;> simp [add,extend]

theorem source (syntaxOk : BlockStream c.window bs data) (run : Decoded c s h bs out t) :
    ∃ x, scan s h.length bs = some x ∧ Correct c out t x ∧
      ∀ d, x.need.fits d → x.need.agrees c d →
        BlockStream d.window bs data ∧ Decoded d s h bs out t := by
  obtain ⟨y,e,⟨close,fit,len,endEq⟩,move⟩ := chain run
  refine ⟨extend (width bs) y,by simp [scan_eq,e],
    ⟨(Need.close_fixed _).join close,Need.join_fits.mpr
      ⟨Need.fixed_fits.mpr ((wire syntaxOk).mp syntaxOk),fit⟩,len,endEq⟩,?_⟩
  intro d ok same
  obtain ⟨limit,works⟩ := Need.join_fits.mp ok
  exact ⟨(wire syntaxOk).mpr (Need.fixed_fits.mp limit),
    move d works (Need.agrees_join same).2⟩

theorem iff_move (syntaxOk : BlockStream c.window bs data) (run : Decoded c s h bs out t)
    (got : scan s h.length bs = some x) (same : x.need.agrees c d) :
    BlockStream d.window bs data ∧ Decoded d s h bs out t ↔ x.need.fits d := by
  constructor
  · rintro ⟨stream,sem⟩
    obtain ⟨y,e,⟨_,ok,_⟩,_⟩ := source stream sem
    rw [got,Option.some.injEq] at e
    rwa [e]
  · intro ok
    obtain ⟨y,e,_,move⟩ := source syntaxOk run
    rw [got,Option.some.injEq] at e
    subst y
    exact move _ ok same

end RCompress.Zstd.Projection
