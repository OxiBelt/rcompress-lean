import RCompress.Formats.Zstd.Catalogue.Allocation.ReceiverMinimum

namespace RCompress.Zstd.Catalogue.Allocation
open Relabel

/-- An executable end-to-end operation. The receiver manifest is returned
    separately from the ordinary Zstandard bytes. -/
def bundle (c : Contract) (es : List Entry) (pool : List Nat) (k : Nat) (xs : Bytes) :
    Option (List Entry × Bytes) := do
  if c.scope = Scope.localUse ∧ pool.Nodup ∧ pool.all (· < 2^32) ∧ xs ≠ [] then
    let a ← (provision c es).toOption
    let fs ← readSeries (xs.length/8) xs
    let ids := es.map Entry.slot
    if ids.length ≤ (usable fs ids pool).length then
      let _ ← concatenate (decodeFrame a.settings) k fs
      let f := allocate fs ids pool
      let (_,ys) ← remap a es f xs
      return (shifted f es,ys)
    else none
  else none

variable {c : Contract} {es ds : List Entry} {pool : List Nat} {k : Nat}
  {xs ys : Bytes} {fs : List Frame} {a : Store c}

theorem packageIff :
    bundle c es pool k xs = some (ds,ys) ↔
      c.scope = Scope.localUse ∧ pool.Nodup ∧ FiniteIds pool ∧ xs ≠ [] ∧
      ∃ a fs, ∃ out : Bytes, ∃ b, provision c es = .ok a ∧ Series fs xs ∧
        es.length ≤ (usable fs (es.map Entry.slot) pool).length ∧
        Joined (FrameOutput a.settings) fs out ∧ out.length ≤ k ∧
        ds = shifted (allocate fs (es.map Entry.slot) pool) es ∧
        remap a es (allocate fs (es.map Entry.slot) pool) xs = some (b,ys) := by
  have opts (s : Store c) : (provision c es).toOption = some s ↔ provision c es = .ok s := by
    cases provision c es <;> simp [Except.toOption]
  constructor
  · rw [bundle];split
    next accepts =>
      intro hit
      have bounded := accepts.2.2.1
      have ne := accepts.2.2.2
      obtain ⟨a,raw,more⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨fs,read,post⟩ := Option.bind_eq_some_iff.mp more
      dsimp only at post
      split at post
      next enough =>
        obtain ⟨out,got,done⟩ := Option.bind_eq_some_iff.mp post
        obtain ⟨⟨b,z⟩,actual,endAt⟩ := Option.bind_eq_some_iff.mp done
        cases endAt
        obtain ⟨ok,limit⟩ := (concatenate_exact (frame_exact a.settings) ..).mp got
        exact ⟨accepts.1,accepts.2.1,by simpa [FiniteIds] using bounded,ne,
          a,fs,out,b,(opts a).mp raw,series_iff.mp read,by simpa using enough,ok,limit,rfl,actual⟩
      next => contradiction
    next => simp
  · rintro ⟨scope,unique,high,ne,a,fs,out,b,old,wire,room,delivered,limit,rfl,res⟩
    have got := (concatenate_exact (frame_exact a.settings) k fs out).mpr ⟨delivered,limit⟩
    have check : pool.all (· < 2^32) = true := by simpa [FiniteIds] using high
    rw [bundle,ite_eq_left ⟨scope,unique,check,ne⟩]
    simp only [↓reduceIte,(opts a).mpr old,Option.bind_eq_bind,Option.bind_some,
      series_iff.mpr wire,List.length_map,room,got,res,Option.pure_def]

end RCompress.Zstd.Catalogue.Allocation
