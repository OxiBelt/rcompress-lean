import RCompress.Cost.ContentWidth
import RCompress.Formats.Container.DirectoryRow

namespace RCompress.Container.Access
open Wire ByteGrammar

theorem copy_width {e : Entry} {r : Row} (ok : recover e = some r) :
    3 ≤ e.head.length ∧ e.head.length ≤ 599 := by
  obtain ⟨⟨n,k,raw⟩,size,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,valid,_,eq⟩ := run_iff.mp size
  obtain ⟨h,read,_⟩ := Option.bind_eq_some_iff.mp more
  have := header_width (all_iff.mp read)
  have := Varint.bound valid
  rw [eq,List.length_append];omega

theorem entry_width {e : Entry} {r : Row} {bs : Bytes} (ok : Entry.parser.accepts e bs)
    (seen : recover e = some r) : 5 ≤ bs.length ∧ bs.length ≤ 617 := by
  have cap := copy_width seen
  obtain ⟨_,_,_,address,sub,rfl⟩ := ok
  obtain ⟨_,v,rfl⟩ := bind_pure.mp sub
  obtain ⟨_,header,rfl⟩ := blob_iff.mp v
  have := Varint.bound address
  have := Varint.bound header
  rw [List.length_append,List.length_append]
  dsimp only at cap
  omega

end RCompress.Container.Access
