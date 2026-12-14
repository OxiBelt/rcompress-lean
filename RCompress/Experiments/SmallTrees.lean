import RCompress.Formats.Deflate.DirectScript
import RCompress.Formats.Deflate.Streams

namespace RCompress.Deflate.Short
open Wire LZ RCompress.Deflate.Dynamic

inductive Case where
  | sparse
  | one
  | three
  | four
  deriving Repr, DecidableEq, BEq

def casesList := [Case.sparse,.one,.three,.four]
def rule (c : Case) : Rule := if c = .sparse then .canonical else .complete

def h : Case → List Nat
  | .sparse => [0,0,1,0,1]
  | .one => [0,0,1] ++ List.replicate 14 0 ++ [1]
  | .three => [2,0,2,2] ++ List.replicate 9 0 ++ [2]
  | .four => [1,0,2,3] ++ List.replicate 7 0 ++ [3]

def table (c : Case) : Metadata := ⟨257,1,h c,by cases c <;> decide +kernel⟩

def ending : Case → Nat
  | .sparse => 8
  | .one => 1
  | .three => 3
  | .four => 4

def active : Case → Nat
  | .sparse | .one => 1
  | .three => 8
  | .four => 16

def ll (c : Case) := List.replicate (257-active c) 0 ++ List.replicate (active c) (ending c)

def dd (c : Case) := [if active c = 1 then ending c else 0]

def b (c : Case) : Books :=
  ⟨ll c,dd c,by cases c <;> decide +kernel,by cases c <;> decide +kernel⟩

def program : Case → List Run
  | .sparse => [⟨18,117⟩,⟨18,117⟩,⟨8,0⟩,⟨8,0⟩]
  | .one => [⟨18,117⟩,⟨18,117⟩,⟨1,0⟩,⟨1,0⟩]
  | .three => [⟨18,117⟩,⟨18,110⟩,⟨3,0⟩,⟨3,0⟩,⟨16,3⟩,⟨0,0⟩]
  | .four => [⟨18,117⟩,⟨18,102⟩,⟨4,0⟩,⟨16,2⟩,⟨16,2⟩,⟨16,2⟩,⟨0,0⟩]

def header (c : Case) := (table c).bits ++ Script.write (table c) (program c)
def encoded (c : Case) := true::false::true::(header c++body (b c).ll (b c).dd [])

def price : Case → Nat
  | .sparse => 47
  | .one => 86
  | .three => 84
  | .four => 83

theorem header_spec (c : Case) : HeaderSpec (rule c) (b c) (header c) := by
  have valid : (table c).valid (rule c) := by cases c <;> unfold Metadata.valid <;> decide +kernel
  have go : Script.applyRuns (table c) none (program c) =
      some ((b c).literals++(b c).distances) := by cases c <;> decide +kernel
  exact .trees (meta_encoding.mpr ⟨valid,rfl⟩) (by cases c <;> decide +kernel)
    rfl (Script.applies go) (by cases c <;> decide +kernel)

theorem wire (c : Case) : Stream (rule c) 32768 [] [] (pack (encoded c)) := by
  have ready : Ready (b c).ll (b c).dd [] := ⟨(by
    change 0 < PrefixCode.width (b c).literals 256
    cases c <;> decide +kernel),by simp⟩
  exact (StreamBits.last (.dynamic (header_spec c)
    ⟨[],body_encoding.mpr ⟨ready,rfl⟩,.nil _⟩)).pack

theorem size (c : Case) :
    (header c).length = price c ∧
    ((b c).ll.word 256).length = ending c ∧
    (encoded c).length = if c = .sparse then 58 else 90 := by
  have eq : ((b c).ll.word 256).length = PrefixCode.width (b c).literals 256 :=
    PrefixCode.book_size ..
  simp only [encoded,header,List.length_cons,List.length_append,Script.priced,meta_size,
    body,emit,eq]
  cases c <;> decide +kernel

theorem sparse : ¬ Legal .complete (ll .sparse) (dd .sparse) := by decide +kernel

end RCompress.Deflate.Short
