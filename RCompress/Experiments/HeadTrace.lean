import RCompress.Experiments.HeadSplit
import RCompress.Formats.Brotli.Resume.Normal

namespace RCompress.Brotli.Limit.Peak.Offset
open Wire Resume

variable {e : Environment} {pos : Nat} {c : Coding} {s : Categories} {h mid : History}
  {a b : Bits} {n : Nat} {lastFlag : Bool} {kind : Kind} {dest : Stage}

theorem traceBody (body : Body e c s h n mid a)
    (later : Trace (pos+a.length) (after e mid lastFlag) dest b) :
    Trace pos (.body e h lastFlag c s n) dest (a ++ b) := by
  induction body generalizing pos with
  | endBlock ok => exact .next (.close ok) later
  | command p cmd valid action limit _ ih =>
    rw [List.append_assoc]
    rw [List.length_append,← Nat.add_assoc] at later
    exact .next (.issue p cmd valid action limit) (ih later)

theorem tracePayload (payload : Payload e pos h kind mid a)
    (later : Trace (pos+a.length) (after e mid lastFlag) dest b) :
    Trace pos (.payload e h lastFlag kind) dest (a ++ b) := by
  cases payload with
  | empty => exact .next .empty later
  | skip ok => exact .next (.skip ok) later
  | literals ok => exact .next (.raw ok) later
  | commands spec =>
    obtain ⟨_,_,_,_,code,body,rfl⟩ := spec
    rw [List.append_assoc]
    rw [List.length_append,← Nat.add_assoc] at later
    exact .next (.codes code) (traceBody body later)

theorem traceBlock (block : MetaBlock e pos h lastFlag mid a)
    (later : Trace (pos+a.length) (after e mid lastFlag) dest b) :
    Trace pos (.head e h) dest (a ++ b) := by
  cases block with
  | block head payload =>
    rw [List.append_assoc]
    rw [List.length_append,← Nat.add_assoc] at later
    exact .next (.head head) (tracePayload payload later)

def point (ctx : ContextTables) (src : Sources) (flag : Bool) :=
  Stage.payload (environment ctx src (startWindow flag)) (history flag) true (.coded 50640)

theorem path (ctx : ContextTables) (src : Sources) (flag : Bool) :
    Trace 0 (.start ctx src flag) (point ctx src flag) (base flag) := by
  let w := startWindow flag
  let e := environment ctx src w
  have ok : w.Valid flag := by unfold w startWindow;cases flag <;> simp [Window.Valid]
  have wRead := window_read ok []
  rw [List.append_nil] at wRead
  have final := Uniform.final_ok (n := 50640) (by decide) (by decide)
  rw [base,List.append_assoc]
  refine .next (.init (accept_of_run wRead)) (traceBlock (initial flag e rfl _) ?_)
  rw [← List.append_nil (Uniform.finalHeader 50640)]
  exact (Trace.next (pos := 0+w.wire.length+(first flag).length)
      (Step.head (e := e) (h := history flag) final) Trace.nil)

theorem reachesCut (ctx : ContextTables) (src : Sources) (flag : Bool) :
    (Resume.start ctx src flag).feed (expected flag).length (pack (lead flag)) =
      ⟨point ctx src flag,stalled flag⟩ := by
  have bound : (point ctx src flag).demand ≤ (expected flag).length := by
    rw [expected,List.length_append,source,List.length_replicate]
    simp [point,Stage.demand,Header.size,history,History.put]
  have aligned : (0+(base flag++stalled flag).length)%8 = 0 := by
    rw [← lead,whole];cases flag <;> decide
  have missed : Resume.read (point ctx src flag) (stalled flag) = none := by
    change ((coding flag).run (stalled flag)).map _ = none
    rw [(size flag).2.1];rfl
  rw [Cursor.feed,Resume.start,(split flag).1]
  exact ((path ctx src flag).absorb bound _ aligned).trans (pump_none missed)

end RCompress.Brotli.Limit.Peak.Offset
