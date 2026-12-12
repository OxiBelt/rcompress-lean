import RCompress.Algorithms.Portable

namespace RCompress.Shared.Padded
open Wire Brotli Uniform Shared.One Split

theorem literals_congr (c d : Coding) (modes : c.modes = d.modes) (map : c.litMap = d.litMap)
    (same : c.literals = d.literals) (t : ContextTables) (s : Category) (x y : UInt8) (rev : Bytes)
    (n : Nat) :
    literals t c s x y rev n = literals t d s x y rev n := by
  induction n generalizing s x y rev with
  | zero => rfl
  | succ n ih => simp only [literals,modes,Coding.literal,map,same,ih]

variable {n d r : Nat} {b : UInt8} {cmd dist : Code} {bits : Bits}

theorem legal (hi : n ≤ 16777216) : (fillCommand n).Valid := by
  simp [fillCommand,Command.Valid]
  omega

theorem last (e : Environment) (h : History) (b : UInt8) (dist : Code) (pos : 0 < n)
    (hi : n ≤ 16777216)
    (read : ∀ tail, cmd.symbol.run (bits ++ tail) = some (tagOf (fillCommand n),tail)) :
    Body e (Duo.tables b cmd dist) {} h n (h.put (List.replicate n b))
      (bits ++ tailOf (fillCommand n)) := by
  let op : Instruction := ⟨List.replicate n b,none,{}⟩
  let next := h.put op.literals
  have size : next.bytes.size = h.bytes.size + n := by simp [next,op,History.put]
  have hit : (plan e (Duo.tables b cmd dist) {} h n).accepts op (bits ++ tailOf (fillCommand n)) := by
    apply accept_of_run
    have command := Fused.opcode (literal := b) dist (legal hi) read []
    rw [List.append_nil] at command
    obtain ⟨x,y,lit⟩ := literal_read false b (q 2) 0 e.context (h.prior 1) (h.prior 2) [] n []
    rw [literals_congr (books false b (q 2) 0) (Duo.tables b cmd dist) rfl rfl rfl] at lit
    simp only [plan,instruction,Grammar.run_bind,command,Option.bind_some,
      show (fillCommand n).insert = n from rfl,gt_iff_lt,Nat.lt_irrefl,↓reduceIte,lit,
      Grammar.run_pure]
    rfl
  have stop : Body e (Duo.tables b cmd dist) op.categories next
      (n-(next.bytes.size-h.bytes.size)) next [] := by
    rw [size,Nat.add_sub_cancel_left,Nat.sub_self]
    exact .endBlock rfl
  have spec := Body.command pos hit (show True from trivial) rfl (Nat.le_of_eq size) stop
  rw [List.append_nil] at spec
  exact spec

def control (d r : Nat) (b : UInt8) :=
  Duo.controls b (tagOf (q d)) (tagOf (fillCommand r)) (tag d) (tag d)

def data (d r : Nat) :=
  Duo.payload (tagOf (q d)) (tagOf (fillCommand r)) (tag d) (tag d)
    (tailOf (q d)) (tailOf (fillCommand r)) (payload d) []

def raw (d r : Nat) (b : UInt8) :=
  [false] ++ (finalHeader (d+r) ++ (control d r b ++ data d r))

def emit (d r : Nat) (b : UInt8) := pack (raw d r b)

theorem spec (ctx : ContextTables) (src : Sources) (b : UInt8)
    (lo : 2 ≤ d) (fit : d ≤ src.lz.size) (pos : 0 < r) (hi : d+r ≤ 16777216) :
    Stream ctx src true (emit d r b) (seed src.lz d ++ List.replicate r b) := by
  let e := environment ctx src ⟨16,false⟩
  have first := init e lo fit (by omega)
  have cap : tag d < 64 := (ordinary first.pos first.cap).1
  have good := valid lo (by omega)
  obtain ⟨cmd,cb⟩ := Duo.exists_code (command_roundtrip good []).1
    (command_roundtrip (legal (show r ≤ 16777216 by omega)) []).1
  obtain ⟨dist,db⟩ := Duo.exists_code cap cap
  have w : (window true).accepts ⟨16,false⟩ [false] := accept_of_run rfl
  have header := Duo.accepted b cb db
  have trailing := last e (seeded src.lz d) b dist pos (by omega) cb.2.2
  have read := p.inverse_read ({} : History).recent first.pos (ordinary first.pos first.cap) []
  simp only [List.append_nil] at read
  change (p.distance ({} : History).recent (tag d)).run (payload d) = some (d,[]) at read
  have method : Fused.Uses (q d) dist (tag d) (Duo.left (tag d) (tag d)) := db.2.1
  have joined := Fused.push good rfl cb.2.1 method read first.action first.size trailing
  have body : Body e (Duo.tables b cmd dist) {} {} (d+r)
      ((seeded src.lz d).put (List.replicate r b)) (data d r) := by
    simpa only [data,Duo.payload,Fused.part,Duo.right,↓reduceIte,List.append_nil,List.nil_append,
      List.append_assoc,show (q d).copy = d from rfl] using joined
  exact ⟨_,_,_,_,w,.last (.block (final_ok (by omega) hi)
    (.commands ⟨_,_,_,_,header,body,rfl⟩)),by simp [History.put,seeded],unpack_pack _⟩

end RCompress.Shared.Padded
