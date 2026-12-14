import RCompress.Formats.Zstd.CaptureChain

namespace RCompress.Zstd.Retarget.Fused
open LZ SplitReplay

def empty : Total := ⟨0,XXH.start,.zero,0⟩

def verify (t : Total) (flag : Bool) (cs : Option Nat) :=
  if flag then cs == some (XXH.result t.digest).toUInt32.toNat else cs == none

def totalRequest (g : Goal) (h : Header) (t : Total) : Request :=
  ⟨g.demand ((Need.fixed t.outer).join t.need),g.cap,t.position,h.dictionary,h.checksum⟩

def offer (p : Policy) (g : Goal) (k : Nat) (z : Packet) : Option Request := do
  if z.header.window ≤ p.maxWindow then
    let d ← chooseDictionary p z.header.dictionary
    let t ← walk (SplitReplay.source p z.header d) d.tracks (Ring.create 0) k empty z.blocks
    if lengthOK z.header.content t.position ∧ verify t z.header.checksum z.checksum then
      some (totalRequest g z.header t)
    else none
  else none

theorem run_eq (p : Policy) (h : Header) (d : Dictionary) (k : Nat) (bs : List Block) :
    walk (SplitReplay.source p h d) d.tracks (Ring.create 0) k empty bs =
      (do let (out,_) ← blocks (context p h d) d.tracks [] k bs
          let x ← Projection.analyze (Projection.view d.tracks) 0 bs
          return ⟨out.length,XXH.feed XXH.start out,x.need,Projection.width bs⟩) := by
  have e := walk_eq (src := SplitReplay.source p h d) (h := []) (Ring.blank _)
    d.tracks k empty rfl bs
  simpa only [context_eq,List.length_nil,Nat.zero_add,empty,Need.zero_join,Nat.zero_max] using e

theorem offer_eq (p : Policy) (g : Goal) (k : Nat) (z : Packet) :
    offer p g k z = (SplitReplay.single p k z.frame).bind fun _ => inspect p g z := by
  rw [offer,SplitReplay.single_eq,Packet.frame,decodeFrame]
  simp only [bounded_blocks_eq,inspect,Projection.scan_eq,run_eq]
  split
  next =>
    cases chooseDictionary p z.header.dictionary with
    | none => rfl
    | some d =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      cases done : blocks (context p z.header d) d.tracks [] k z.blocks with
      | none => rfl
      | some pair =>
        obtain ⟨xs,t⟩ := pair
        obtain ⟨x,got,⟨_,_,len,_⟩,_⟩ := Projection.chain (blocks_exact.mp done).1
        simp only [List.length_nil] at got
        simp only [got,Option.bind_some,Option.map_some,Option.pure_def,verify,check,XXH.checksum,
          XXH.hash,totalRequest,Projection.extend,len]
        split <;> split <;> rfl
  next => rfl

def checked (p : Policy) (g : Goal) (k : Nat) (xs : Bytes) : Option Plan := do
  let (z,keep) ← separate xs
  let q ← offer p g k z
  return ⟨z.header,q,keep⟩

theorem checked_eq : checked = Retarget.checked := by
  funext p g k xs
  simp only [checked,Retarget.checked,offer_eq,Option.bind_eq_bind,Option.bind_assoc]

end RCompress.Zstd.Retarget.Fused
