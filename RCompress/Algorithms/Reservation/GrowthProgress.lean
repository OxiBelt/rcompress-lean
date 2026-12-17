import RCompress.Algorithms.Reservation.GrowingPump

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

def Tracks (sent : Bytes) {q : Settings} (flow : Flow q) (ref : Resume.Cursor) :=
  Mirrors q sent flow.control flow.state ref.stage ∧ flow.suffix = ref.suffix

variable {q : Settings} {c : Buffer.Control} {w : Nat} {sent : Bytes}
    {b : Bank} {h : History} {e : Environment}
    {u v : State} {s t : Resume.Stage} {bs r : Bits}
    {flow : Flow q} {ref : Resume.Cursor}

theorem simulated {c : Buffer.Control} {u : State} {s : Resume.Stage}
    (ok : Mirrors q sent c u s) (bs : Bits) (live : Live q c u) :
    Tracks sent (drive q c u bs live) (Resume.pump q.limit s bs) := by
  rw [drive]
  split
  next miss =>
    have same := ok.read bs
    rw [miss] at same
    generalize read : Resume.read s bs = result at same
    cases same
    rw [Resume.pump_none read]
    exact ⟨ok,rfl⟩
  next v r hit =>
    obtain ⟨t,step,next⟩ := ok.step hit
    rw [Resume.pump_step step,← ok.progress next,← next.demand]
    split
    · exact simulated next r _
    · exact ⟨ok,rfl⟩
termination_by (q.limit-u.stored.size+bs.length,u.rank)
decreasing_by apply live.shorter <;> assumption

theorem Tracks.feed (ok : Tracks sent flow ref) (input : Bytes) :
    Tracks sent (flow.feed input) (ref.feed q.limit input) := by
  rw [Flow.feed,Resume.Cursor.feed,ok.2]
  exact simulated ok.1 _ _

theorem starting (q : Settings) (ctx : ContextTables) (src : Sources) (ext : Bool) :
    Tracks [] (Growth.begin q ctx src ext) ((Resume.start ctx src ext).feed q.limit []) := by
  rw [Resume.Cursor.feed,Resume.pump_none (by rfl)]
  exact ⟨.start,rfl⟩

def Flow.out (flow : Flow q) := flow.state.pending

def Flow.finish (flow : Flow q) :=
  match flow.state with
  | .done .. => decide (Resume.EndFill flow.suffix)
  | _ => false

theorem Tracks.finish (ok : Tracks sent flow ref) :
    (if flow.finish then some (sent++flow.out.toList) else none) = ref.finish := by
  rcases flow with ⟨c,u,r,_⟩
  rcases ref with ⟨s,l⟩
  obtain ⟨rel,eq⟩ := ok
  dsimp only at eq rel
  subst l
  cases rel with
  | done valid =>
    simp only [Flow.finish,decide_eq_true_eq,Flow.out,State.pending,State.stored,
      Resume.Cursor.finish,valid.bytes]
  | _ => rfl

theorem terminalFill {bank : Bank} (endState : flow.state = .done bank w) :
    flow.finish = true ↔ flow.suffix.length < 8 ∧
      flow.suffix = List.replicate flow.suffix.length false := by
  simp [Flow.finish,endState,Resume.EndFill]

/-- A complete last-block declaration can still have illegal end fill. -/
theorem badFillSteps (ctx : ContextTables) (src : Sources) (ext : Bool) :
    let e := environment ctx src ⟨24,false⟩
    Rolling.read (.start ctx src ext) (unpack [255]) =
        some (.head e {},[true,true,true,true]) ∧
    Rolling.read (.head e {}) [true,true,true,true] =
        some (.payload e {} true .done,[true,true]) ∧
    Rolling.read (.payload e {} true .done) [true,true] =
        some (.done {} (capacity e),[true,true]) ∧
    ¬ Resume.EndFill [true,true] :=
  ⟨rfl,rfl,rfl,by decide⟩

theorem badFill (ctx : ContextTables) (src : Sources) (ext : Bool) (k : Nat) :
    Brotli.decode ctx src ext k [255] = none := by rfl

end RCompress.Brotli.Growth
