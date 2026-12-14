import RCompress.Formats.Container.PriceCopy
import RCompress.Cost.EntryPeeks

namespace RCompress.Container.Access
open Wire ByteGrammar

/-- Only the amount and stride are needed during early rejection. -/
def hint : ByteGrammar (Nat × Nat) := do
  let ((_,copySize),lead) ← lengths.capture
  let price ← skim copySize
  return (price,lead.length+copySize)

theorem hint_ok {r : Row} {bs : Bytes} (ok : Item r bs) :
    ∃ pre tail, hint.accepts (r.charge,bs.length) pre ∧
      pre.length ≤ 38 ∧ bs = pre++tail := by
  obtain ⟨e,valid,found⟩ := ok
  obtain ⟨lead,head,rfl⟩ := entry_iff.mp valid
  obtain ⟨a,b,read,s,eq⟩ := skim_prefix found
  have := header_bound head
  refine ⟨lead++a,b,?_,by rw [List.length_append];omega,by rw [eq,List.append_assoc]⟩
  rw [List.length_append]
  exact compose (x := ((e.ptr,e.head.length),lead)) ⟨head,rfl⟩
    (bind_pure.mpr ⟨_,read,rfl⟩)

def quoteEntry (s : Region) : Option (Nat × Nat) := do
  let ((amount,n),used) ← s.probe hint 38
  if used ≤ n ∧ 5 ≤ n ∧ n ≤ 617 ∧ n ≤ s.count then return (amount,n) else none

theorem quote_ok {s : Region} {r : Row} {n : Nat} (ok : Complete s r n) :
    quoteEntry s = some (r.charge,n) := by
  have range := complete_size ok
  obtain ⟨bs,rest,item,rfl,eq⟩ := ok
  obtain ⟨pre,tail,pos,cap,wire⟩ := hint_ok item
  have matchHead : s.probe hint 38 = some ((r.charge,bs.length),pre.length) :=
    Region.probe_iff.mpr ⟨_,tail++rest,pos,rfl,cap,by rw [eq,wire,List.append_assoc]⟩
  have valid : pre.length ≤ bs.length := by rw [wire,List.length_append];omega
  simp [quoteEntry,matchHead,valid,range]

end RCompress.Container.Access
