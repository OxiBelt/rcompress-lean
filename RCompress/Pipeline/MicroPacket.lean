import RCompress.Pipeline.MicroIdle

namespace RCompress.Brotli.Micro
open Wire Rolling LZ

structure Sink (k : Nat) where
  output : Buffer
  current : Cursor k

def Valid (k : Nat) (d : Option (Sink k)) (f : Bytes → Option Bytes) :=
  match d with
  | none => ∀ input, f input = none
  | some state => Idle k state.output.toList f state.current

def finalPart (u : Node) : Bundle := ⟨u.out,.plain []⟩

def settle {k : Nat} (q : Nat) (out : Buffer) (c : Cursor k) : Option (Sink k) := do
  let done ← c.clip
  return ⟨(finalPart done.node).send q 0 out,done.drain⟩

variable {k q : Nat} {f : Bytes → Option Bytes} {out : Buffer} {c : Cursor k}

theorem settled (pos : 0 < q) (idle : Idle k out.toList f c) :
    Valid k (settle q out c) f := by
  have ready := normalize idle
  rw [settle]
  cases cut : c.clip with
  | none => rw [cut] at ready;exact ready
  | some x =>
    rw [cut] at ready
    have ok : Idle k out.toList f x := ready
    have eq : (finalPart x.node).bytes = x.node.out.toList := List.append_nil _
    change Idle k _ _ _
    simp only [Bundle.sent _ pos,List.drop_zero,eq]
    exact ok.drain

def collect (q : Nat) (c : Cursor k) (out : Buffer) : Option (Sink k) :=
  match h : pull q c with
  | .bad | .move .. => none
  | .stop u r => settle q out ⟨u,r,stopped h⟩
  | .emit data next r =>
    collect q ⟨next (),r,(sent_out h).1⟩ (data.send q 0 out)
termination_by score k c.node c.suffix
decreasing_by exact (sent_out h).2.1

theorem correctPacket (pos : 0 < q) (c : Cursor k) (out : Buffer) {f : Bytes → Option Bytes}
    (ok : Same k out.toList f c.node c.suffix) :
    Valid k (collect q c out) f := by
  obtain ⟨v,live,eq⟩ := ok.known
  obtain ⟨term,truth⟩ := pull_ok live q
  rw [← eq] at truth
  rw [collect];split
  next hit => rw [hit] at truth;exact truth
  next hit => rw [hit] at term;contradiction
  next hit =>
    rw [hit] at truth;exact settled pos truth
  next data after rest hit =>
    rw [hit] at truth
    apply correctPacket pos
    rw [Bundle.sent _ pos,List.drop_zero]
    exact truth.1
termination_by score k c.node c.suffix
decreasing_by rename_i found;exact (sent_out found).2.1

end RCompress.Brotli.Micro
