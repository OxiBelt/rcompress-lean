import RCompress.Cost.ChargeQuestion

namespace RCompress.Container.Access.Prefix
open Wire ByteGrammar

def withoutCodec : ByteGrammar (Nat × Nat) := do
  let ((_,copySize),lead) ← lengths.capture
  let (n,field) ← Varint.field.capture
  return (n+field.length-copySize,lead.length+copySize)

theorem raw : Works (fun r => r.header.codec = .raw) 27 withoutCodec := by
  rintro r bs ⟨e,entry,got⟩ codec
  obtain ⟨pre,first,rfl⟩ := entry_iff.mp entry
  have width := header_bound first
  obtain ⟨⟨n,k,raw⟩,size,more⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨field,valid,_,eq⟩ := run_iff.mp size
  have cap := Varint.bound valid
  obtain ⟨h,_,done⟩ := Option.bind_eq_some_iff.mp more
  split at done
  next room =>
    cases done
    have yes : h.codec = .raw := codec
    refine ⟨pre++field,raw,?_,by rw [List.length_append];omega,by rw [eq,List.append_assoc]⟩
    rw [List.length_append]
    refine compose (x := ((e.ptr,e.head.length),pre)) ⟨first,rfl⟩ ?_
    refine bind_pure.mpr ⟨(n,field),⟨valid,rfl⟩,?_⟩
    simp only [Row.charge,yes,Codec.count,Option.getD_none,eq,List.length_append]
    simp
    omega
  next => contradiction

end RCompress.Container.Access.Prefix
