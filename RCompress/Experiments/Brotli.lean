import RCompress.Formats.Brotli.Compressed

namespace RCompress.Experiments.Br
open Brotli Wire

/-- Three single-type categories, no direct or postfix offset bits,
    one literal tree, one distance tree, three singleton codes. -/
def singleton (limit x : Nat) := low 2 1 ++ simpleBits limit [x] false

def oneCommand (literal : UInt8) (q : Command) (distance : Nat) : Bits :=
  List.replicate 13 false ++ singleton 256 literal.toNat ++
    singleton 704 (tagOf q) ++ singleton 64 distance ++ tailOf q

def emptyStatic : Sources :=
  let words : WordList := ⟨[0,0,0,0,1],#[1,2,3,4,5,6,7,8]⟩
  let transforms := #[Transform.mk [] .identity [],Transform.mk [] (.omitFirst 4) []]
  { staticLists := [⟨words,transforms⟩] }

def standardEnv (s : Standard) : Environment := ⟨s.context,ordinary s,65520,false⟩

def stalled (s : Standard) :=
  compressed {standardEnv s with sources := emptyStatic} {} 1
    (oneCommand 0 ⟨0,4,true⟩ 0)

def sharedCopy (s : Standard) : Option History :=
  let h : History := {bytes := #[7,8,9,10]}
  let env := {standardEnv s with sources := {lz := #[1,2,3], staticLists := []}}
  copy env h ⟨16,6,10,0⟩ 10

/-- Empty dictionary words twice, then a switch (two count bits) to
    a literal-only last command. All codebooks are singleton. -/
def silentThenLiteral (s : Standard) (count : Nat) :=
  let env := {standardEnv s with sources := emptyStatic}
  let commands : Category := {
    size := 2, codes := some ⟨.single 1,.single 0⟩, remaining := count }
  let books : Coding := ⟨⟨0,0,false⟩,#[0],Array.replicate 64 0,#[0,0,0,0],
    #[.single 65],#[.single (tagOf ⟨0,4,true⟩),.single (tagOf ⟨1,2,true⟩)],#[.single 0]⟩
  run env books {commands := commands} {} 1 [false,false,true]

end RCompress.Experiments.Br
