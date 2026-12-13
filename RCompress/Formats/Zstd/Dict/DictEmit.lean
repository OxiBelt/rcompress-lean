import RCompress.Formats.Zstd.Dict.DictRepeat

namespace RCompress.Zstd.Dict
open Wire

structure Program where
  pool : Bytes
  sequences : List Sequence

def Program.run (p : Program) (c : Content) (rule : WindowRule) (xs : Bytes) :=
  xs.length ≤ 131072 ∧ ∃ last, Executes ⟨131072,c.data,rule⟩ c.repeats [] p.pool p.sequences xs last

def payload (t : Tables) (mode : Use) (p : Program) : Option Bytes := do
  let a ← pool t.book mode p.pool
  let b ← repeatSection t.seq p.sequences
  if (a++b).length ≤ 131072 then some (a++b) else none

def transmit (id : Nat) (t : Tables) (mode : Use) (p : Program) (hashed : Bool) (xs : Bytes) :=
  (payload t mode p).map fun bytes => frame id [lastBlock bytes] hashed xs

variable {c : Content} {t : Tables} {mode : Use} {p : Program} {r : WindowRule}
  {s : Spelling} {hashed : Bool} {xs bs dict : Bytes}

theorem coded (tables : Seq.TablesSized t.seq) (run : p.run c r xs)
    (hit : payload t mode p = some bs) :
    bs.length ≤ 131072 ∧
      ∃ last, Part ⟨131072,c.data,r⟩ (c.value t).tracks [] (lastBlock bs) xs last := by
  obtain ⟨small,_,ok⟩ := run
  have lit : p.pool.length ≤ 131072 := by rw [ok.account] at small;omega
  obtain ⟨a,tree,more⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨b,seq,endAt⟩ := Option.bind_eq_some_iff.mp more
  split at endAt
  next fit =>
    cases endAt
    exact ⟨fit,_,.coded rfl rfl (sent lit tree) (repeated tables seq) ok small⟩
  next => contradiction

theorem transmitted (tables : Seq.TablesSized t.seq) (bound : c.id < 2^32)
    (run : p.run c r xs) (hit : transmit c.id t mode p hashed xs = some bs) :
    Stream (policy (c.value t) r) bs xs := by
  obtain ⟨data,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨small,_,ok⟩ := coded tables run found
  exact single (d := c.value t) bound small ok _

def recover (r : WindowRule) (k : Nat) (dict : Bytes) (parts : List Bytes) := do
  let d ← readDictionary r dict
  Incremental.file (policy d r) k parts

theorem endToEnd (tables : Sends s t) (ok : write r c s t tables = some dict)
    (run : p.run c r xs) (hit : transmit c.id t mode p hashed xs = some bs)
    (parts : List Bytes) (eq : parts.flatten = bs) (k : Nat) :
    recover r k dict parts = some xs ↔ xs.length ≤ k := by
  have bound : c.id < 2^32 := by
    rw [write] at ok;split at ok
    next yes => exact yes.1.2.1
    next => contradiction
  rw [recover,inverts tables ok]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [Incremental.file_exact,eq]
  exact ⟨And.right,fun enough => ⟨transmitted tables.sized bound run hit,enough⟩⟩

end RCompress.Zstd.Dict
