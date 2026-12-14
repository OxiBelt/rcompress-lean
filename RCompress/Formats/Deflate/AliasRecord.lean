import RCompress.Formats.Deflate.AliasInflate
import RCompress.Formats.Deflate.WirePath

namespace RCompress.Deflate.Variant
open LZ Wire

/-- Preserve the received dynamic header. Token identities do not
    include a choice of spelling for the final length. -/
inductive Record where
  | stored (data : Bytes)
  | fixed (ts : List Token)
  | coded (books : Dynamic.Books) (head : Bits) (ts : List Token)

def Record.atoms : Record → List Token
  | .stored data => data.map Token.lit
  | .fixed ts | .coded _ _ ts => ts

inductive Section (rule : Dynamic.Rule) (pos : Nat) (last : Bool) : Record → Bits → Prop
  | stored {data x} : Stored.Spec (padding (pos+3)) data x →
      Section rule pos last (.stored data) (last::false::false::x)
  | fixed {ts x} : Events fixedLL fixedD ts x →
      Section rule pos last (.fixed ts) (last::true::false::x)
  | coded {b head ts x} : Dynamic.HeaderSpec rule b head → Events b.ll b.dd ts x →
      Section rule pos last (.coded b head ts) (last::false::true::(head++x))

def parseOne (rule : Dynamic.Rule) (pos k : Nat) :
    Bits → Option (Bool × Record × Bits)
  | last::false::false::xs => do
    let (data,r) ← Stored.read (padding (pos+3)) k xs
    return (last,.stored data,r)
  | last::true::false::xs => do
    let (ts,r) ← tokens fixedLL fixedD (k+1) xs
    return (last,.fixed ts,r)
  | last::false::true::xs => do
    let (b,r) ← Dynamic.readHeader rule xs
    let (ts,tail) ← tokens b.ll b.dd (k+1) r
    return (last,.coded b (xs.take (xs.length-r.length)) ts,tail)
  | _ => none

variable {rule : Dynamic.Rule} {pos k : Nat} {last : Bool} {a : Record} {bs tail : Bits}

theorem Section.bounds (ok : Section rule pos last a bs) :
    3 ≤ bs.length ∧ a.atoms.length < bs.length := by
  cases ok with
  | stored spec =>
    cases spec
    simp only [Record.atoms,List.length_map,List.length_cons,List.length_append,unpack_length]
    omega
  | fixed wire =>
    have := wire.length
    simp only [Record.atoms,List.length_cons];omega
  | coded _ wire =>
    have := wire.length
    simp only [Record.atoms,List.length_cons,List.length_append];omega

theorem given (ok : Section rule pos last a bs) (bound : a.atoms.length ≤ k)
    (tail : Bits) : parseOne rule pos k (bs++tail) = some (last,a,tail) := by
  cases ok with
  | stored spec =>
    simp only [Record.atoms,List.length_map] at bound
    have hit := (Stored.read_iff (rest := tail)).mpr ⟨bound,_,spec,rfl⟩
    simp only [List.cons_append,parseOne,hit,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  | fixed wire =>
    simp only [List.cons_append,parseOne,wire.run (Nat.lt_succ_of_le bound),Option.bind_eq_bind,
      Option.bind_some,Option.pure_def]
  | @coded b head ts x valid body =>
    have header := (Dynamic.header_iff (bs := head++(x++tail)) (rest := x++tail)).mpr
      ⟨_,valid,rfl⟩
    simp only [List.cons_append,parseOne,List.append_assoc,header,Option.bind_eq_bind,
      Option.bind_some,body.run (Nat.lt_succ_of_le bound),List.length_append,Nat.add_sub_cancel,
      List.take_left,Option.pure_def]

theorem consumed (hit : parseOne rule pos k bs = some (last,a,tail)) :
    a.atoms.length ≤ k ∧ ∃ front, Section rule pos last a front ∧ bs = front++tail := by
  unfold parseOne at hit
  split at hit
  · obtain ⟨⟨_,_⟩,ok,done⟩ := Option.bind_eq_some_iff.mp hit
    cases done
    obtain ⟨le,_,wire,rfl⟩ := Stored.read_iff.mp ok
    exact ⟨by simpa [Record.atoms] using le,_,.stored wire,rfl⟩
  · obtain ⟨⟨_,_⟩,ok,done⟩ := Option.bind_eq_some_iff.mp hit
    cases done
    obtain ⟨le,_,wire,rfl⟩ := tokens_iff.mp ok
    exact ⟨Nat.le_of_lt_succ le,_,.fixed wire,rfl⟩
  · obtain ⟨⟨b,r⟩,header,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨ts,t⟩,ok,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    obtain ⟨_,shape,rfl⟩ := Dynamic.header_iff.mp header
    obtain ⟨le,_,wire,rfl⟩ := tokens_iff.mp ok
    simp only [List.length_append,Nat.add_sub_cancel,List.take_left]
    exact ⟨Nat.le_of_lt_succ le,_,.coded shape wire,by simp [List.append_assoc]⟩
  · contradiction

end RCompress.Deflate.Variant
