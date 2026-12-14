import RCompress.Formats.Zstd.BlockNeed

namespace RCompress.Zstd.Projection

def add (x y : Result) : Result := ⟨x.need.join y.need,x.count+y.count,y.next⟩

def analyze (s : State) (p : Nat) : List Block → Option Result
  | [] => some ⟨.zero,0,s⟩
  | b :: bs => do
    let x ← one s p b
    let y ← analyze x.next (p+x.count) bs
    return add x y

/-- Tail-call path. `p` is the initial frame position. The accumulator
    counts bytes since that point. -/
def fold (p : Nat) (acc : Result) : List Block → Option Result
  | [] => some acc
  | b :: bs =>
    match one acc.next (p+acc.count) b with
    | none => none
    | some x => fold p (add acc x) bs

theorem fold_eq (p : Nat) (acc : Result) (bs : List Block) :
    fold p acc bs = (analyze acc.next (p+acc.count) bs).map (add acc) := by
  induction bs generalizing acc with
  | nil => simp [analyze,fold,add]
  | cons b bs ih =>
    rw [fold,analyze]
    cases one acc.next (p+acc.count) b with
    | none => rfl
    | some x =>
      simp only [Option.bind_eq_bind,Option.bind_some,ih,add,← Nat.add_assoc]
      cases analyze x.next (p+acc.count+x.count) bs <;> simp [Need.join_assoc,Nat.add_assoc,add]

variable {c d : Context} {h out data : Bytes} {bs : List Block} {s t : Tracks} {x : Result}

theorem chain (run : Decoded c s h bs out t) :
    ∃ x, analyze (view s) h.length bs = some x ∧ Correct c out t x ∧
      ∀ d, x.need.fits d → x.need.agrees c d → Decoded d s h bs out t := by
  induction run with
  | nil =>
    exact ⟨_,rfl,⟨Need.close_fixed 0,Need.zero_fits,rfl,rfl⟩,fun _ _ _ => .nil ..⟩
  | @cons s u t h b bs a z head _ ih =>
    obtain ⟨x,first,⟨cx,fx,nx,sx⟩,move⟩ := single head
    obtain ⟨y,rest,⟨cy,fy,ny,sy⟩,more⟩ := ih
    rw [List.length_append] at rest
    refine ⟨add x y,?_,⟨cx.join cy,Need.join_fits.mpr ⟨fx,fy⟩,?_,sy⟩,?_⟩
    · simp [analyze,first,sx,nx,rest]
    · simp [add,nx,ny]
    · intro d fit same
      obtain ⟨a,b⟩ := Need.join_fits.mp fit
      obtain ⟨aa,bb⟩ := Need.agrees_join same
      exact .cons (move d a aa) (more d b bb)

theorem exact (got : analyze (view s) h.length bs = some x)
    (run : Decoded c s h bs out t) (same : x.need.agrees c d) :
    Decoded d s h bs out t ↔ x.need.fits d := by
  constructor
  · intro next
    obtain ⟨y,e,⟨_,ok,_⟩,_⟩ := chain next
    rw [got,Option.some.injEq] at e
    rwa [e]
  · intro ok
    obtain ⟨y,e,_,move⟩ := chain run
    rw [got,Option.some.injEq] at e
    subst y
    exact move _ ok same

end RCompress.Zstd.Projection
