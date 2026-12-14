import RCompress.Formats.Deflate.SpliceMany
import RCompress.Formats.Deflate.SpliceShape

namespace RCompress.Deflate.Splice
open Wire LZ

variable {r : Dynamic.Rule} {pos w k : Nat} {ts : List Token} {ps : List Piece}
    {h x raw : Bytes}

theorem segment {ll dd : Alphabet} {bs : Bits} (ok : BodySpec ll dd ts bs) :
    ∀ t ∈ ts, Credit.Inside 3 258 t := by
  intro t mem
  have permit := (body_encoding.mp ok).1.2 t mem
  cases t with
  | lit => trivial
  | copy =>
    obtain ⟨lo,hi,pos,_⟩ := permit
    exact ⟨pos,by omega,lo,hi⟩

theorem Parts.kinds (ok : Parts r ps ts) :
    ∀ t ∈ ts, Credit.Inside 3 258 t := by
  induction ok with
  | nil => simp
  | cons head _ ih =>
    rw [List.forall_mem_append]
    refine ⟨?_,ih⟩
    cases head with
    | fixed code => exact segment code
    | dynamic _ code => exact segment code
    | stored =>
      intro t mem
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      trivial

def rawRead (rule : Dynamic.Rule) (w base k : Nat) (raw : Bytes) := do
  let (ps,ts,rest) ← parse rule (unpack raw)
  if rest.length < 8 then
    let s := Credit.bill ts
    if s.seed ≤ base ∧ s.reach ≤ min 32768 w ∧ s.size ≤ k then some (ps,s) else none
  else none

structure Accept (r : Dynamic.Rule) (w : Nat) (h raw : Bytes) (ps : List Piece)
    (s : Credit.Span) (x : Bytes) : Prop where
  source : ∃ pad ts, Layout r 0 (unpack raw) ps ts pad ∧ pad.length < 8 ∧
    Expands (Fused.policy w) h ts x ∧ s = Credit.bill ts

variable {s : Credit.Span}

theorem Accept.actual (ok : Accept r w h raw ps s x) :
    Stream r w h x raw ∧ Emits r w h x ps ∧ ps ≠ [] ∧ s.size = x.length := by
  obtain ⟨⟨pad,ts,layout,le,valid,rfl⟩⟩ := ok
  have emits : Emits r w h x ps := ⟨_,layout.tokens,valid⟩
  exact ⟨exact.mpr ⟨_,layout.nonempty,layout.original,emits,pad,le,layout.consumed⟩,
    emits,layout.nonempty,Credit.count valid⟩

theorem recognized :
    rawRead r w h.length k raw = some (ps,s) ↔
      ∃ x, Accept r w h raw ps s x ∧ x.length ≤ k := by
  constructor
  · intro found
    obtain ⟨⟨qs,ys,pad⟩,hit,rest⟩ := Option.bind_eq_some_iff.mp found
    have shape := parsing.mp hit
    dsimp only at rest
    split at rest
    next short =>
      split at rest
      next good =>
        cases rest
        have room : Credit.Fits (Fused.policy w) h.length ys :=
          ⟨shape.tokens.kinds,good.1,good.2.1⟩
        obtain ⟨_,valid,le⟩ := (Credit.admitted (h := h) k).mpr ⟨room,good.2.2⟩
        exact ⟨_,⟨_,_,shape,short,valid,rfl⟩,le⟩
      next => contradiction
    next => contradiction
  · rintro ⟨x,⟨pad,ts,layout,short,valid,rfl⟩,limit⟩
    have good := Credit.possible.mp ⟨_,valid⟩
    have le : (Credit.bill ts).size ≤ k := by rw [Credit.count valid];exact limit
    have win : (Credit.bill ts).reach ≤ min 32768 w := good.2.2
    simp only [rawRead,parsing.mpr layout,Option.bind_eq_bind,Option.bind_some,
      short,good.2.1,le,win,and_self,↓reduceIte]

theorem runs (ok : Stream r w h x raw) (le : x.length ≤ k) :
    ∃ ps s, rawRead r w h.length k raw = some (ps,s) ∧ Accept r w h raw ps s x := by
  obtain ⟨ps,ne,origin,⟨ts,parts,valid⟩,pad,short,wire⟩ := exact.mp ok
  have full : Accept r w h raw ps (Credit.bill ts) x :=
    ⟨_,_,⟨ne,origin,parts,wire⟩,short,valid,rfl⟩
  exact ⟨_,_,recognized.mpr ⟨_,full,le⟩,full⟩

end RCompress.Deflate.Splice
