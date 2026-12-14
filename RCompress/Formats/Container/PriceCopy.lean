import RCompress.Formats.Container.FeePrefix
import RCompress.Cost.DirectoryVolume

namespace RCompress.Container.Access
open Wire ByteGrammar

def dataCharge (raw : Nat) : ByteGrammar Nat := u8 >>= fun _ => unitCharge raw

theorem data_prefix {h : Header} {bs : Bytes} (ok : Header.parser.accepts h bs) (raw : Nat) :
    ∃ a b, (dataCharge raw).accepts (h.codec.count.getD raw) a ∧
      a.length ≤ 11 ∧ bs = a++b := by
  obtain ⟨_,tag,_,head,⟨_,_,extra,code,sub,rfl⟩,rfl⟩ := ok
  obtain ⟨_,_,rfl⟩ := bind_pure.mp sub
  obtain ⟨_,tail,read,len,rfl⟩ := unitPrefix code raw
  have one : tag.length = 1 := by rw [head.2];rfl
  exact ⟨_,tail++extra,compose head read,by rw [List.length_append];omega,by simp [List.append_assoc]⟩

def skim (copySize : Nat) : ByteGrammar Nat := do
  let (n,tag) ← Varint.field.capture
  dataCharge (n+tag.length-copySize)

theorem skim_prefix {e : Entry} {r : Row} (ok : recover e = some r) :
    ∃ a b, (skim e.head.length).accepts r.charge a ∧ a.length ≤ 20 ∧ e.head = a++b := by
  obtain ⟨⟨n,k,raw⟩,size,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨field,valid,_,eq⟩ := run_iff.mp size
  obtain ⟨h,read,done⟩ := Option.bind_eq_some_iff.mp more
  split at done
  next room =>
    cases done
    obtain ⟨head,tail,hit,len,rawEq⟩ := data_prefix (all_iff.mp read) (n-raw.length)
    have cap := Varint.bound valid
    have price : n+field.length-e.head.length = n-raw.length := by
      rw [eq,List.length_append];omega
    refine ⟨field++head,tail,?_,by rw [List.length_append];omega,by rw [eq,rawEq,List.append_assoc]⟩
    refine compose (x := (n,field)) ⟨valid,rfl⟩ ?_
    dsimp only
    rw [price]
    exact hit
  next => contradiction

end RCompress.Container.Access
