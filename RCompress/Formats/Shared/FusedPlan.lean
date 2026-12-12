import RCompress.Formats.Shared.Compatibility
import RCompress.Formats.Brotli.Duo

namespace RCompress.Shared.Fused
open Wire Brotli Shared.One

variable {literal : UInt8} {a : Command} {cmd dist : Code} {d sym n len : Nat} {h : History}
  {cmdBits distBits tail : Bits}

def link (e : Environment) (h : History) (sym d len : Nat) : Reference :=
  ⟨sym,d,len,contextID e.context 0 (h.prior 1) (h.prior 2)⟩

def part (a : Command) (cmdBits distBits tail : Bits) :=
  cmdBits ++ (tailOf a ++ (distBits ++ tail))

def Uses (a : Command) (dist : Code) (sym : Nat) (ds : Bits) :=
  if a.implicitDistance then sym = 0 ∧ ds = []
  else ∀ r, dist.symbol.run (ds ++ r) = some (sym,r)

theorem dist_table (cmd dist : Code) (len : Nat) :
    (Duo.tables literal cmd dist).distance 0 len = some dist := by
  have small : min 3 (len-2) < 4 := by omega
  simp [Duo.tables,Uniform.three,Coding.distance,small]

theorem opcode (dist : Code) (ok : a.Valid)
    (read : ∀ r, cmd.symbol.run (cmdBits ++ r) = some (tagOf a,r)) (r : Bits) :
    (command (Duo.tables literal cmd dist) {}).run (cmdBits ++ (tailOf a ++ r)) =
      some ((a,{}),r) := by
  have req (xs) : ({} : Category).request.run xs = some ({},xs) := rfl
  have lookup : (Duo.tables literal cmd dist).commands[0]? = some cmd := rfl
  obtain ⟨fit,tail⟩ := command_roundtrip ok r
  simp only [command,Grammar.run_bind,req,Option.bind_some,lookup,Grammar.requireSome,
    Grammar.run_pure,read,fit,↓reduceIte,tail]

theorem read_ref (cmd : Code) (e : Environment)
    (usage : Uses a dist sym distBits) (resolve : (p.distance h.recent sym).run tail = some (d,[])) :
    (reference e.context (Duo.tables literal cmd dist) {} h.recent a
      ⟨{},h.prior 1,h.prior 2,[]⟩).run (distBits ++ tail) =
      some ((link e h sym d a.copy,{}),[]) := by
  have mode : (Duo.tables literal cmd dist).modes[0]? = some 0 := rfl
  change ((Duo.tables literal cmd dist).params.distance h.recent sym).run _ = _ at resolve
  have req (xs) : ({} : Category).request.run xs = some ({},xs) := rfl
  rw [reference]
  unfold Uses at usage
  split
  next reuse =>
    rw [ite_eq_left reuse] at usage
    obtain ⟨rfl,rfl⟩ := usage
    simp only [Grammar.run_bind,Grammar.run_pure,Option.bind_some,List.nil_append,
      resolve,mode,Grammar.requireSome]
    rfl
  next plain =>
    rw [ite_eq_right plain] at usage
    simp only [Grammar.run_bind,req,Option.bind_some,dist_table,Grammar.requireSome,
      Grammar.run_pure,usage,resolve,mode]
    rfl

theorem command_ok (e : Environment) (pos : 0 < n) (ok : a.Valid) (zero : a.insert = 0)
    (read : ∀ r, cmd.symbol.run (cmdBits ++ r) = some (tagOf a,r))
    (usage : Uses a dist sym distBits)
    (resolve : (p.distance h.recent sym).run tail = some (d,[])) :
    (plan e (Duo.tables literal cmd dist) {} h n).accepts ⟨[],some (link e h sym d a.copy),{}⟩
      (part a cmdBits distBits tail) := by
  apply accept_of_run
  have lit (xs) : (literals e.context (Duo.tables literal cmd dist) {} (h.prior 1) (h.prior 2) []
      a.insert).run xs = some (⟨{},h.prior 1,h.prior 2,[]⟩,xs) := by rw [zero];rfl
  have lt : a.insert < n := by omega
  simp only [part,plan,instruction,Grammar.run_bind,opcode dist ok read,Option.bind_some,
    gt_iff_lt,Nat.not_lt_of_ge (Nat.le_of_lt lt),↓reduceIte,lit,Nat.ne_of_lt lt,
    read_ref cmd e usage resolve,Grammar.run_pure]

theorem push {e : Environment} {next finalState : History} {rest : Bits} (ok : a.Valid)
    (zero : a.insert = 0)
    (read : ∀ r, cmd.symbol.run (cmdBits ++ r) = some (tagOf a,r))
    (usage : Uses a dist sym distBits)
    (resolve : (p.distance h.recent sym).run tail = some (d,[]))
    (action : CopySpec e h (link e h sym d a.copy) next)
    (size : next.bytes.size = h.bytes.size + a.copy)
    (body : Body e (Duo.tables literal cmd dist) {} next n finalState rest) :
    Body e (Duo.tables literal cmd dist) {} h (a.copy+n) finalState
      (part a cmdBits distBits tail ++ rest) := by
  have lo := ok.2.1
  have planOk := command_ok (literal := literal) e (show 0 < a.copy+n by omega) ok zero read usage resolve
  have act : Applies e h ⟨[],some (link e h sym d a.copy),{}⟩ next := by
    change CopySpec e (h.put []) _ _
    simpa [History.put] using action
  refine .command (by omega) planOk (show 0 < a.copy by omega) act (by omega) ?_
  rw [size,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  exact body

end RCompress.Shared.Fused
