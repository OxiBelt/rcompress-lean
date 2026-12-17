import RCompress.Algorithms.Reservation.BoundaryPrediction

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Study

variable {q p : Settings} {sent : Bytes} {f : Flow q} {g : Flow p} {r : Resume.Cursor}

/-- Profiling uses the same feed and delivery functions as consume.
    No history, output array, or unread bit string enters the report. -/
def record (f : Flow q) : List Bytes → List (Event × Charge)
  | [] => []
  | input::rest =>
    let received := f.feed input
    let released := received.drain
    (observed received,actual received.state released.state)::record released rest

def log (q : Settings) (ctx : ContextTables) (src : Sources) (ext : Bool)
    (packets : List Bytes) := record (Growth.begin q ctx src ext) packets

/-- Independent list of events from full-history parser states. -/
def events (limit : Nat) (r : Resume.Cursor) : List Bytes → List Event
  | [] => []
  | packet::rest =>
    let next := r.feed limit packet
    reference r.stage.produced next :: events limit next rest

theorem correspond (parts : List Bytes) (ok : Tracks sent f r) (clear : f.out = #[]) :
    record f parts = (events q.limit r parts).map fun e => (e,predict q e) := by
  induction parts generalizing sent f r with
  | nil => rfl
  | cons packet more ih =>
    have sentEq : r.stage.produced = sent.length := by
      rw [← ok.1.size,Bank.size,ok.1.space.2]
      change sent.length+f.out.size = _
      rw [clear];rfl
    rw [record,events,List.map_cons]
    have next := ok.feed packet
    rw [ih next.drain (Flow.empty _),charged,equal next,sentEq]

theorem exact (q : Settings) (ctx : ContextTables) (src : Sources) (ext : Bool)
    (parts : List Bytes) :
    log q ctx src ext parts =
      (events q.limit ((Resume.start ctx src ext).feed q.limit []) parts).map
        fun e => (e,predict q e) :=
  correspond parts (starting q ctx src ext) rfl

theorem length (q : Settings) (ctx : ContextTables) (src : Sources) (ext : Bool)
    (parts : List Bytes) :
    (log q ctx src ext parts).length = parts.length := by
  unfold log
  generalize Growth.begin q ctx src ext = f
  induction parts generalizing f with
  | nil => rfl
  | cons x xs ih => rw [record,List.length_cons,List.length_cons,ih]

end Study

end RCompress.Brotli.Growth
