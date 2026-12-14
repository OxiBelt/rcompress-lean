import RCompress.Formats.Zstd.CaptureFrame
import RCompress.Formats.Zstd.WidthExtent

namespace RCompress.Zstd.Retarget.Dispatch

def offer (p : Policy) (g : Goal) (k : Nat) (z : Packet) : Option Request := do
  if z.header.checksum then Fused.offer p g k z
  else if z.header.window ≤ p.maxWindow ∧ z.checksum = none then
    let d ← chooseDictionary p z.header.dictionary
    let (x,w) ← Inspect.Width.all d.tracks z.blocks
    if x.need.fits (context p z.header d) ∧ x.count ≤ k ∧
        lengthOK z.header.content x.count then
      return ⟨g.demand ((Need.fixed w).join x.need),g.cap,
        x.count,z.header.dictionary,z.header.checksum⟩
    else none
  else none

theorem offer_eq (p : Policy) (g : Goal) (k : Nat) (z : Packet) :
    offer p g k z = Fused.offer p g k z := by
  rw [offer]
  split
  next => rfl
  next flag =>
    simp only [Inspect.Width.all_eq,Option.bind_eq_bind,Option.bind_map,Function.comp_def]
    rw [Fused.offer_eq,SplitReplay.single_eq]
    have discard (f : Option Bytes) (m : Option Request) :
        (f.bind fun _ => m) = ((f.map List.length).bind fun _ => m) := by
      cases f <;> rfl
    rw [discard,← Inspect.single_eq,Packet.frame,Inspect.single,ite_eq_right flag,
      Inspect.Width.scan_eq]
    split
    next =>
      simp only [inspect,Inspect.scan,Option.bind_eq_bind]
      cases chooseDictionary p z.header.dictionary with
      | none => rfl
      | some d =>
        simp only [Option.bind_some]
        cases hit : Inspect.scanWith Inspect.one d.tracks 0 z.blocks with
        | none => rfl
        | some x =>
          have h : Inspect.analyze d.tracks 0 z.blocks = some x := by
            rw [← Inspect.scan_eq]; exact hit
          simp only [Option.bind_some,Projection.scan_eq,Inspect.erase h,Option.map_some,
            Projection.extend,Inspect.Count.erase]
          split <;> rfl
    next => rfl

def checked (p : Policy) (g : Goal) (k : Nat) (xs : Bytes) : Option Plan := do
  let (z,keep) ← separate xs
  let q ← offer p g k z
  return ⟨z.header,q,keep⟩

theorem checked_eq : checked = Retarget.checked := by
  rw [← Fused.checked_eq]
  funext p g k xs
  simp only [checked,Fused.checked,offer_eq]

end RCompress.Zstd.Retarget.Dispatch
