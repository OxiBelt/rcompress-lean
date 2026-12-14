import RCompress.Formats.Zstd.MoveChoice
import RCompress.Cost.ZstdExtremal

namespace RCompress.Zstd.Retarget.Dispatch
open Expansion

theorem measures (n p : Nat) (t : Projection.State) :
    Projection.analyze t p (runs n) = some ⟨.fixed 131072,131072*(n+1),t⟩ ∧
    Projection.width (runs n) = 131072 := by
  induction n generalizing p with
  | zero => simp [Projection.analyze,Projection.one,Projection.add,Projection.width,
      Projection.outer,Block.extent,runs,fill]
  | succ n ih =>
    obtain ⟨sem,width⟩ := ih (p+131072)
    simp [runs,Projection.analyze,Projection.one,fill,sem,Projection.add,
      Projection.width,Projection.outer,Block.extent,width,Need.join,Need.fixed,
      Nat.mul_succ]
    omega

def input (n : Nat) := (sizedHeader 0).bytes ++ encoded (runs n)

theorem exact_credit (g : Goal) (k n : Nat) :
    checked http g k (input n) =
      if 131072*(n+1) ≤ k then
        some ⟨⟨131072,0,none,false⟩,⟨131072,g.cap,131072*(n+1),0,false⟩,encoded (runs n)⟩
      else none := by
  let z : Packet := ⟨⟨131072,0,none,false⟩,runs n,none⟩
  obtain ⟨wire,_,plain⟩ := repeated n
  have tag := (header_ok (by decide : 0 < 4)).1
  have openEq : separate (input n) = some (z,encoded (runs n)) :=
    separate_iff.mpr ⟨_,_,[],tag,wire,rfl,rfl,(List.append_nil _).symm⟩
  let out : Bytes := List.replicate (131072*(n+1)) 0
  have sem : FrameOutput http z.frame out := .standard (d := emptyDictionary)
    (by change 131072 ≤ httpMax; decide) (by rfl) (plain_blocks wire plain [] noTracks)
    (.inl rfl) (.inl ⟨rfl,rfl⟩)
  have geometry : inspect http g z = some ⟨131072,g.cap,131072*(n+1),0,false⟩ := by
    have dict : chooseDictionary http z.header.dictionary = some emptyDictionary := rfl
    obtain ⟨a,b⟩ := measures n 0 (Projection.view emptyDictionary.tracks)
    rw [inspect,dict]
    simp only [z,Option.bind_eq_bind,Option.bind_some,Projection.scan_eq,a,b,Projection.extend,
      Option.map_some,Option.pure_def]
    unfold Goal.demand
    cases g.rule with
    | none => rfl
    | some r => cases r <;> rfl
  rw [checked_eq,Retarget.checked,openEq,SplitReplay.single_eq]
  simp only [Option.bind_eq_bind,Option.bind_some]
  split
  next room =>
    rw [(frame_exact http ..).mpr ⟨sem,by simp [out,room]⟩]
    simp only [Option.bind_some,geometry,Option.pure_def]
    rfl
  next small =>
    cases e : decodeFrame http k z.frame with
    | none => rfl
    | some other =>
      obtain ⟨alt,le⟩ := (frame_exact http ..).mp e
      have enough : out.length = 131072*(n+1) := List.length_replicate
      have full := (frame_exact http out.length _ _).mpr ⟨sem,Nat.le_refl _⟩
      have less := (frame_exact http out.length _ _).mpr ⟨alt,by omega⟩
      have same := Option.some.inj (full.symm.trans less)
      rw [← same] at le
      omega

end RCompress.Zstd.Retarget.Dispatch
