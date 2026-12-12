import RCompress.Formats.Shared.Modes

namespace RCompress.Shared.Fused
open Wire Brotli Shared.One Split

def head (m : Mode) (d r : Nat) :=
  Duo.controls 0 (tagOf (q d)) (tagOf (m.lastCmd r)) (tag d) (m.second d)

def body (m : Mode) (d r : Nat) :=
  Duo.payload (tagOf (q d)) (tagOf (m.lastCmd r)) (tag d) (m.second d)
    (tailOf (q d)) (tailOf (m.lastCmd r)) (payload d) (m.lastTail d)

def raw (m : Mode) (d r : Nat) :=
  (win d).wire ++ (Uniform.finalHeader (d+r) ++ (head m d r ++ body m d r))

def emit (m : Mode) (d r : Nat) := pack (raw m d r)

variable {d r : Nat} {m : Mode} {cmd dist : Code} {e : Environment}

theorem commands (first : Step e {} d d (seeded e.sources.lz d))
    (room : d ≤ e.window) (ok : m.enabled r) (lo : 2 ≤ r) (hi : r ≤ 16777216)
    (cb : Duo.Reads 704 (tagOf (q d)) (tagOf (m.lastCmd r)) cmd)
    (db : Duo.Reads 64 (tag d) (m.second d) dist) :
    Body e (Duo.tables 0 cmd dist) {} {} (d+r) (m.next (seeded e.sources.lz d) d r)
      (body m d r) := by
  have more := m.continuation first room ok lo hi cb db
  have uses : Uses (q d) dist (tag d) (Duo.left (tag d) (m.second d)) := db.2.1
  have read := p.inverse_read ({} : History).recent first.pos (ordinary first.pos first.cap) []
  simp only [List.append_nil] at read
  change (p.distance ({} : History).recent (tag d)).run (payload d) = some (d,[]) at read
  have part1 := push (valid first.lo first.hi) rfl cb.2.1 uses read first.action first.size more
  simpa only [part,body,Duo.payload,List.append_assoc,show (q d).copy = d from rfl] using part1

theorem ready (m : Mode) (pos : 0 < d) (bound : d ≤ 67108860) : m.second d < 64 := by
  unfold Mode.second
  split
  · decide
  · exact (ordinary pos bound).1

theorem spec (ctx : ContextTables) (src : Sources)
    (x : 2 ≤ d) (fit : d ≤ src.lz.size) (cap : d ≤ 16777200)
    (y : 2 ≤ r) (hi : d+r ≤ 16777216) (ok : m.enabled r) :
    Stream ctx src true (emit m d r) (LZ.periodic src.lz.toList d (d+r)) := by
  let e := environment ctx src (win d)
  have first := init e x fit (by omega)
  obtain ⟨cmd,cb⟩ := Duo.exists_code (command_roundtrip (valid x (by omega)) []).1
    (command_roundtrip (Mode.legal ok y (by omega)) []).1
  obtain ⟨dist,db⟩ := Duo.exists_code (show tag d < 64 from (ordinary first.pos first.cap).1)
    (ready m first.pos first.cap)
  have control : (coding e.large).accepts ({},Duo.tables 0 cmd dist) (head m d r) := by
    rw [show e.large = false from regular d]
    exact Duo.accepted 0 cb db
  have proof := commands first (capacity d cap) ok y (by omega) cb db
  exact ⟨_,_,_,_,wb d,.last (.block (Uniform.final_ok (by omega) hi)
    (.commands ⟨_,_,_,_,control,proof,rfl⟩)),(grown src.lz first.pos fit r).symm,unpack_pack _⟩

end RCompress.Shared.Fused
