import RCompress.Formats.Brotli.Reference.UniformHeader

namespace RCompress.Brotli.Singleton
open Wire Encode

open Shared

variable {c : Choice} {d n : Nat}

def Choice.ref (c : Choice) (d n : Nat) : Reference := ⟨c.index.code,d,n,0⟩
def Choice.data (c : Choice) (n : Nat) := tailOf (One.q n) ++ c.tail

theorem commandBits (c : Choice) (valid : (One.q n).Valid) (rest : Bits) :
    (command (c.tables n) {}).run (tailOf (One.q n) ++ rest) = some ((One.q n,{}),rest) := by
  obtain ⟨fit,hit⟩ := command_roundtrip valid rest
  change ((if tagOf (One.q n) < 704 then do
      let result ← commandLengths (tagOf (One.q n))
      pure (result,({} : Category))
    else Grammar.reject) : Grammar _).run _ = _
  simp only [fit,↓reduceIte,Grammar.run_bind,hit,Option.bind_some,Grammar.run_pure]

theorem referenceBits (t : ContextTables) (ok : c.Valid d) (n : Nat) :
    (reference t (c.tables n) {} {} (One.q n) ⟨{},0,0,[]⟩).run c.tail =
      some ((c.ref d n,{}),[]) := by
  have read := Index.read ok.2 []
  rw [List.append_nil] at read
  change ((c.tables n).params.distance {} c.index.code).run c.tail = _ at read
  have next : ({} : Category).request.run c.tail = some ({},c.tail) := rfl
  have dist : (c.tables n).distance 0 n = some (.single c.index.code) := by
    have small : min 3 (n-2) < 4 := by omega
    simp [Choice.tables,Coding.distance,small]
  have mode : (c.tables n).modes[0]? = some 0 := rfl
  simp only [reference,show (One.q n).implicitDistance = false from rfl,Bool.false_eq_true,
    ↓reduceIte,Grammar.run_bind,next,Option.bind_some,show (One.q n).copy = n from rfl,
    dist,Grammar.requireSome,Code.symbol,Grammar.run_pure,read,mode]
  rfl

theorem step (e : Environment) (ok : c.Valid d) (legal : (One.q n).Valid)
    {size : Nat} (pos : 0 < size) :
    (plan e (c.tables n) {} {} size).accepts ⟨[],some (c.ref d n),{}⟩ (c.data n) := by
  apply accept_of_run
  have cmd := commandBits c legal c.tail
  have inserted : (literals e.context (c.tables n) {} (History.prior {} 1)
      (History.prior {} 2) [] (One.q n).insert).run c.tail =
      some (⟨{},0,0,[]⟩,c.tail) := rfl
  simp only [Choice.data,plan,instruction,Grammar.run_bind,cmd,Option.bind_some,
    show ¬(One.q n).insert > size by simp [One.q],
    show (One.q n).insert ≠ size from (Nat.ne_of_gt pos).symm,
    ↓reduceIte,inserted,referenceBits e.context ok,Grammar.run_pure]

end RCompress.Brotli.Singleton
