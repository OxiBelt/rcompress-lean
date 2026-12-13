import RCompress.Formats.Deflate.BlockPath
import RCompress.Formats.Deflate.Streams

namespace RCompress.LZ

theorem expands_append {p : Limits} {h out : Bytes} {ts ys : List Token} :
    Expands p h (ts++ys) out ↔
      ∃ a b, Expands p h ts a ∧ Expands p (h++a) ys b ∧ out = a++b := by
  induction ts generalizing h out with
  | nil => simp
  | cons t ts ih =>
    rw [List.cons_append,expands_cons]
    constructor
    · rintro ⟨x,tail,step,later,rfl⟩
      obtain ⟨a,b,path,rest,rfl⟩ := ih.mp later
      refine ⟨x++a,b,.cons step path,?_,(List.append_assoc ..).symm⟩
      rwa [← List.append_assoc]
    · rintro ⟨a,b,path,rest,rfl⟩
      obtain ⟨x,y,first,later,rfl⟩ := expands_cons.mp path
      refine ⟨x,y++b,first,ih.mpr ⟨_,_,later,?_,rfl⟩,List.append_assoc ..⟩
      rwa [List.append_assoc]

end RCompress.LZ

namespace RCompress.Deflate.Live
open Wire LZ RCompress.Deflate.Dynamic

variable {rule : Rule} {w pos : Nat} {bs : Bits} {ts : List Token} {h out : Bytes}

theorem path_stream (pos : Nat) (h out : Bytes) (bs : Bits) (ts : List Token)
    (syntaxOk : Path rule pos .entry bs ts) (data : Expands (Fused.policy w) h ts out) :
    StreamBits rule w pos h out bs := by
  obtain ⟨last,x,y,a,b,unit,rest,eq,rfl⟩ := read_block syntaxOk
  obtain ⟨part,tail,first,second,join⟩ := expands_append.mp data
  have block : Block rule w pos h last part x := block_eq.mpr ⟨_,unit,first⟩
  have short : y.length < bs.length := by
    have := block.progress
    rw [eq,List.length_append];omega
  cases last with
  | true =>
    obtain ⟨rfl,rfl⟩ := ended.mp rest
    have nil := expands_nil.mp second
    rw [eq,join,nil,List.append_nil,List.append_nil]
    exact .last block
  | false =>
    have later := path_stream (pos+x.length) (h++part) tail y b rest second
    rw [eq,join]
    exact .cons block later
termination_by bs.length
decreasing_by assumption

theorem stream_path (wire : StreamBits rule w pos h out bs) :
    ∃ ts, Path rule pos .entry bs ts ∧ Expands (Fused.policy w) h ts out := by
  induction wire with
  | @last pos h out data b =>
    obtain ⟨ts,one,valid⟩ := block_eq.mp b
    have final : Path rule (pos+data.length) (finish true) [] [] := ended.mpr ⟨rfl,rfl⟩
    exact ⟨ts,by simpa using one.then_path final,valid⟩
  | cons head _ ih =>
    obtain ⟨ts,one,valid⟩ := block_eq.mp head
    obtain ⟨ys,path,rest⟩ := ih
    exact ⟨ts++ys,one.then_path path,expands_append.mpr ⟨_,_,valid,rest,rfl⟩⟩

theorem equivalent :
    StreamBits rule w pos h out bs ↔
      ∃ ts, Path rule pos .entry bs ts ∧ Expands (Fused.policy w) h ts out :=
  ⟨stream_path,fun ⟨_,trace,valid⟩ => path_stream _ _ _ _ _ trace valid⟩

end RCompress.Deflate.Live
