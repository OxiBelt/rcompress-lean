import RCompress.Formats.Zstd.InspectPart

namespace RCompress.Zstd.Inspect

def add (x y : Count) : Count := ⟨x.need.join y.need,x.count+y.count,y.next⟩

def analyze (s : Tracks) (p : Nat) : List Block → Option Count
  | [] => some ⟨.zero,0,s⟩
  | b :: bs => do
    let x ← one s p b
    let y ← analyze x.next (p+x.count) bs
    return add x y

abbrev Step := Tracks → Nat → Block → Option Count

def walk (step : Step) (p : Nat) (acc : Count) : List Block → Option Count
  | [] => some acc
  | b :: bs =>
    match step acc.next (p+acc.count) b with
    | none => none
    | some x => walk step p (add acc x) bs

theorem walk_eq (p : Nat) (acc : Count) (bs : List Block) :
    walk one p acc bs = (analyze acc.next (p+acc.count) bs).map (add acc) := by
  induction bs generalizing acc with
  | nil => simp [analyze,walk,add]
  | cons b bs ih =>
    rw [walk,analyze]
    cases one acc.next (p+acc.count) b with
    | none => rfl
    | some x =>
      simp only [Option.bind_eq_bind,Option.bind_some,ih,add,← Nat.add_assoc]
      cases analyze x.next (p+acc.count+x.count) bs <;> simp [Need.join_assoc,Nat.add_assoc,add]

def scanWith (step : Step) (s : Tracks) (p : Nat) (bs : List Block) :=
  walk step p ⟨.zero,0,s⟩ bs

def scan := scanWith one

theorem scan_eq : scan = analyze := by
  funext s p bs
  rw [scan,scanWith,walk_eq]
  cases analyze s p bs <;> simp [add]

variable {c : Context} {h out : Bytes} {s t : Tracks} {p n : Nat} {b : Block}
  {bs : List Block} {x : Count}

theorem of_blocks (run : Decoded c s h bs out t) :
    ∃ x, analyze s h.length bs = some x ∧ x.need.fits c ∧ x.count = out.length ∧ x.next = t := by
  induction run with
  | nil => exact ⟨_,rfl,Need.zero_fits,rfl,rfl⟩
  | @cons s u t h b bs a z head _ ih =>
    obtain ⟨f,first,ok,len,last⟩ := of_part head
    obtain ⟨g,rest,fit,sz,endEq⟩ := ih
    rw [List.length_append] at rest
    exact ⟨add f g,by simp [analyze,first,last,len,rest],Need.join_fits.mpr ⟨ok,fit⟩,
      by simp [add,len,sz],endEq⟩

theorem blocks_exist (got : analyze s h.length bs = some x) (ok : x.need.fits c) :
    ∃ out, Decoded c s h bs out x.next ∧ out.length = x.count := by
  induction bs generalizing h s x with
  | nil => cases got; exact ⟨_,.nil ..,rfl⟩
  | cons b bs ih =>
    rw [analyze] at got
    obtain ⟨f,first,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨g,rest,last⟩ := Option.bind_eq_some_iff.mp more
    cases last
    obtain ⟨left,right⟩ := Need.join_fits.mp ok
    obtain ⟨a,head,len⟩ := part_exists first left
    obtain ⟨z,tail,sz⟩ := ih (h := h ++ a) (s := f.next) (x := g)
      (by rwa [List.length_append,len]) right
    exact ⟨_,.cons head tail,by simp [add,len,sz]⟩

theorem exact :
    (∃ out, Decoded c s h bs out t ∧ out.length = n) ↔
      ∃ x, scan s h.length bs = some x ∧ x.need.fits c ∧ x.count = n ∧ x.next = t := by
  rw [scan_eq]
  constructor
  · rintro ⟨out,run,rfl⟩
    exact of_blocks run
  · rintro ⟨x,got,ok,rfl,rfl⟩
    exact blocks_exist got ok

theorem erase_one (got : one s p b = some x) :
    Projection.one (Projection.view s) p b = some x.erase := by
  unfold one at got
  split at got
  next kind =>
    obtain ⟨⟨pool,book,z⟩,lit,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨qs,tables⟩,codes,next⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨a,found,last⟩ := Option.bind_eq_some_iff.mp next
    split at last
    next =>
      cases last
      obtain ⟨_,_,sectionEq,eq⟩ := Literals.exact_read.mp lit
      simp [Projection.one,Projection.view,kind,eq,Projection.skip_exact sectionEq,
        codes,found,Count.erase]
    next => contradiction
  next kind =>
    split at got
    next => cases got; simp [Projection.one,kind,Count.erase]
    next => contradiction

theorem erase (got : analyze s p bs = some x) :
    Projection.analyze (Projection.view s) p bs = some x.erase := by
  induction bs generalizing s p x with
  | nil => cases got; rfl
  | cons b bs ih =>
    rw [analyze] at got
    obtain ⟨f,first,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨g,rest,last⟩ := Option.bind_eq_some_iff.mp more
    cases last
    have tail := ih rest
    rw [Projection.analyze]
    simp [erase_one first,Count.erase,tail,Projection.add,add]

end RCompress.Zstd.Inspect
