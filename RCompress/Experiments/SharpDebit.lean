import RCompress.Formats.Deflate.DirectScript
import RCompress.Formats.Deflate.Events
import RCompress.Formats.Deflate.Encode

namespace RCompress.Deflate.Cutoff
open LZ Wire PrefixCode RCompress.Deflate.Dynamic

inductive Case where
  | seed
  | free
  | bytes
  deriving Repr, DecidableEq, BEq

def casesList := [Case.seed,.free,.bytes]

def history (c : Case) : Bytes := if c = .seed then [255] else []

def tokens : Case → List Token
  | .seed => List.replicate 9 (.copy 1 3)
  | .free => .lit 255 :: List.replicate 9 (.copy 1 3)
  | .bytes => List.replicate 11 (.lit 255)

def plain : Case → Bytes
  | .seed => List.replicate 27 255
  | .free => List.replicate 28 255
  | .bytes => List.replicate 11 255

def ll : Case → List Nat
  | .seed => List.replicate 256 0 ++ [1,1]
  | .free => List.replicate 255 0 ++ [2,2,1]
  | .bytes => List.replicate 255 0 ++ [1,1]

def fields (c : Case) :=
  [0,0,1] ++ List.replicate 12 0 ++ (if c = .free then [2,0,2] else [0,0,1])

def desc (c : Case) : Metadata :=
  ⟨(ll c).length,1,fields c,by cases c <;> decide +kernel⟩

def book (c : Case) : Books := ⟨ll c,[1],by cases c <;> decide +kernel,by decide⟩

def script : Case → List Run
  | .seed => [⟨18,117⟩,⟨18,117⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩]
  | .free => [⟨18,117⟩,⟨18,116⟩,⟨2,0⟩,⟨2,0⟩,⟨1,0⟩,⟨1,0⟩]
  | .bytes => [⟨18,117⟩,⟨18,116⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩]

def header (c : Case) := (desc c).bits ++ Script.write (desc c) (script c)

def adaptive (c : Case) := true::false::true::
    (header c ++ body (book c).ll (book c).dd (tokens c))

def fixed (c : Case) := fixedBlock true (tokens c)

theorem valid (c : Case) : Expands limits (history c) (tokens c) (plain c) :=
  LZ.decode_iff.mp (by cases c <;> decide +kernel)

theorem trees (c : Case) : HeaderSpec .complete (book c) (header c) := by
  have ok : (desc c).valid .complete := by cases c <;> unfold Metadata.valid <;> decide +kernel
  have path : Script.applyRuns (desc c) none (script c) = some (ll c++[1]) :=
    by cases c <;> decide +kernel
  exact .trees (meta_encoding.mpr ⟨ok,rfl⟩) rfl rfl (Script.applies path)
    (by cases c <;> decide +kernel)

theorem supported (c : Case) : Ready (book c).ll (book c).dd (tokens c) := by
  have left : (Training.left (tokens c)).all (fun i => 0 < width (ll c) i) = true := by
    cases c <;> decide +kernel
  have right : (Training.right (tokens c)).all (fun i => 0 < width [1] i) = true := by
    cases c <;> decide +kernel
  exact Training.ready _ (valid c) (fun _ h => of_decide_eq_true (List.all_eq_true.mp left _ h))
    (fun _ h => of_decide_eq_true (List.all_eq_true.mp right _ h))

theorem witness (c : Case) :
    Stream .complete 32768 (history c) (plain c) (pack (adaptive c)) ∧
    Stream .complete 32768 (history c) (plain c) (pack (fixed c)) ∧
    (pack (adaptive c)).length + 1 = (pack (fixed c)).length := by
  refine ⟨(StreamBits.last (w := 32768) (.dynamic (trees c)
    ⟨_,body_encoding.mpr ⟨supported c,rfl⟩,valid c⟩)).pack,
    (StreamBits.last (fixed_block (valid c) _ _ _)).pack,?_⟩
  rw [pack_length,pack_length]
  simp only [adaptive,fixed,fixedBlock,header,List.length_cons,List.length_append,meta_size,
    Script.priced,Training.body_price,fixed_body_length _ 1]
  cases c <;> decide +kernel

end RCompress.Deflate.Cutoff
