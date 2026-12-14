import RCompress.Formats.Deflate.AliasLearned
import RCompress.Formats.Deflate.ZeroHeader

namespace RCompress.Deflate.Variant.Dual
open LZ Wire RCompress.Deflate.Dynamic

def code (b : Books) := Describe.Zeros.coder.encode b

def close (prefixBits payload : Bits) := true::false::true::(prefixBits++payload)

def trial (ts : List Token) (f : Bool) :=
  let b := Learn.book f ts
  close (code b) (shortest b ts)

def original (ts : List Token) :=
  let b := Training.train ts
  close (code b) (body b.ll b.dd ts)

variable {ts : List Token} {f : Bool} {head bits : Bits}

theorem fee (ts : List Token) (f : Bool) :
    HeaderSpec .complete (Learn.book f ts) (code (Learn.book f ts)) :=
  Describe.Zeros.coder.ok (Learn.book f ts) (Training.counts (Learn.sample f ts)) (Training.legal (Learn.sample f ts))

theorem eligible (valid : Ready fixedLL fixedD ts) (f : Bool) :
    Events (Learn.book f ts).ll (Learn.book f ts).dd ts (shortest (Learn.book f ts) ts) :=
  (optimal (Learn.safe valid f)).1

theorem code_best {b : Books} (cnt : CountsOK b) (law : Legal .complete b.literals b.distances)
    (ok : HeaderSpec .complete b head) : (code b).length ≤ head.length := by
  simpa only [code,Describe.Zeros.coder] using Describe.Zeros.optimal cnt law ok

theorem compete (headOk : HeaderSpec .complete (Learn.book f ts) head)
    (bodyOk : Events (Learn.book f ts).ll (Learn.book f ts).dd ts bits) :
    (trial ts f).length ≤ (close head bits).length := by
  have prefixBits := code_best (b := Learn.book f ts) (Training.counts (Learn.sample f ts))
    (Training.legal (Learn.sample f ts)) headOk
  have payload := (optimal bodyOk).2
  simp only [trial,close,List.length_cons,List.length_append]
  omega

theorem strict_ready (valid : Ready fixedLL fixedD ts) :
    BodySpec (Training.train ts).ll (Training.train ts).dd ts
      (body (Training.train ts).ll (Training.train ts).dd ts) :=
  body_encoding.mpr ⟨Learn.trained valid,rfl⟩

theorem strict_le (valid : Ready fixedLL fixedD ts) :
    (trial ts false).length ≤ (original ts).length := by
  have old := (optimal (Events.strict (strict_ready valid))).2
  simp only [trial,Learn.book,Learn.identity,original,close,List.length_cons,List.length_append]
  omega

theorem ordinary (valid : Ready fixedLL fixedD ts) :
    let b := Training.train ts
    Section .complete 0 true (.coded b (code b) ts) (original ts) :=
  .coded (Describe.Zeros.coder.ok (Training.train ts) (Training.counts ts) (Training.legal ts))
    (Events.strict (strict_ready valid))

theorem legal (valid : Ready fixedLL fixedD ts) (f : Bool) :
    let b := Learn.book f ts
    Section .complete 0 true (.coded b (code b) ts) (trial ts f) :=
  .coded (fee ts f) (eligible valid f)

end RCompress.Deflate.Variant.Dual
