import RCompress.Formats.Brotli.ModeProgram
import RCompress.Formats.Brotli.MeasuredBody

namespace RCompress.Brotli.Bridge
open Wire Resize

structure Parsed (α : Type) where
  value : α
  output : History
  rest : Bits
  demand : Nat

def readSection (e : Environment) (pos : Nat) (h : History) :
    Kind → Bits → Option (Parsed Section)
  | .done, bits => some ⟨.empty,h,bits,0⟩
  | .metadata n, bits => ((alignedLiteral pos n).run bits).map fun (xs,r) =>
      ⟨.aligned xs,h,r,0⟩
  | .raw n, bits => ((alignedLiteral pos n).run bits).map fun (xs,r) =>
      ⟨.aligned xs,h.put xs,r,0⟩
  | .coded n, bits => do
    let (p,tail) ← (scan e.large).run bits
    let a ← audit e (p.coder e.large) p.base.categories h n tail 0
    let cmd := tail.take (tail.length-a.rest.length)
    return ⟨.coded p cmd,a.output,a.rest,a.peak⟩

variable {e : Environment} {h out : History} {pos k : Nat} {kind : Kind} {sec : Section}
  {bs : Bits} {ss : List Site} {res : Parsed Section}

theorem Accepts.read (yes : Accepts e h kind out sec ss) (pos : Nat) (rest : Bits) :
    readSection e pos h kind (sec.bits e.large pos ++ rest) = some ⟨sec,out,rest,bound ss⟩ := by
  cases yes with
  | empty => rfl
  | @skip n xs len | @raw n xs len =>
    have valid : (alignedLiteral pos n).accepts xs ((Section.aligned xs).bits e.large pos) :=
      ⟨len,rfl⟩
    simp only [readSection,Grammar.run_append _ valid,Option.map_some,bound]
  | coded control tr =>
    simp only [readSection,Section.bits,List.append_assoc,Grammar.run_append _ control,
      Option.bind_eq_bind,Option.bind_some,tr.read,List.length_append,Nat.add_sub_cancel,
      List.take_left,Nat.zero_max,Option.pure_def]

theorem readSection_sound (got : readSection e pos h kind bs = some res) :
    ∃ ss, Accepts e h kind res.output res.value ss ∧
      bs = res.value.bits e.large pos ++ res.rest ∧ res.demand = bound ss := by
  cases kind with
  | done => cases got; exact ⟨_,.empty,rfl,rfl⟩
  | metadata n =>
    obtain ⟨⟨xs,rest⟩,read,done⟩ := Option.map_eq_some_iff.mp got
    obtain ⟨front,ok,rfl⟩ := (Grammar.run_iff ..).mp read
    cases done
    exact ⟨_,.skip ok.1,congrArg (· ++ rest) ok.2,rfl⟩
  | raw n =>
    obtain ⟨⟨xs,rest⟩,read,done⟩ := Option.map_eq_some_iff.mp got
    obtain ⟨front,ok,rfl⟩ := (Grammar.run_iff ..).mp read
    cases done
    exact ⟨_,.raw ok.1,congrArg (· ++ rest) ok.2,rfl⟩
  | coded n =>
    rw [readSection] at got
    obtain ⟨⟨p,tail⟩,read,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨a,run,done⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨cmd,ss,tr,rfl,peak⟩ := observed run
    have head := (properties read).2.2.1
    rw [head] at read
    obtain ⟨_,accept,eq⟩ := (Grammar.run_iff ..).mp read
    have valid : Readable p e.large := by
      rw [Readable,List.append_cancel_right eq]
      exact accept
    cases done
    simp only [List.length_append,Nat.add_sub_cancel,List.take_left]
    refine ⟨_,.coded valid tr,?_,by simpa using peak⟩
    rw [head,Section.bits,List.append_assoc]

end RCompress.Brotli.Bridge
