import RCompress.Algorithms.Reservation.GrowingStorage

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

variable {q : Settings} {α : Type}

/-- The output consumer is independent of the history controller.
    Its final state becomes visible through consume only on success. -/
def send (sink : α → LZ.Buffer → α) (p : α × Flow q) (part : Bytes) : α × Flow q :=
  let f := p.2.feed part
  (sink p.1 f.out,f.drain)

def Flow.walk (f : Flow q) (sink : α → LZ.Buffer → α) (acc : α) (parts : List Bytes) :=
  parts.foldl (Growth.send sink) (acc,f)

def Extends (value : Bytes → α) (sink : α → LZ.Buffer → α) :=
  ∀ sent (chunk : LZ.Buffer), sink (value sent) chunk = value (sent ++ chunk.toList)

variable {value : Bytes → α} {sink : α → LZ.Buffer → α}

theorem delivered (law : Extends value sink) (parts : List Bytes) {sent : Bytes}
    {f : Flow q} {ref : Resume.Cursor} (ok : Tracks sent f ref) (clear : f.out = #[]) :
    let result := f.walk sink (value sent) parts
    ∃ total, result.1 = value total ∧ Tracks total result.2 (ref.chunks q.limit parts) ∧
      result.2.out = #[] := by
  induction parts generalizing sent f ref with
  | nil => exact ⟨sent,rfl,ok,clear⟩
  | cons x xs ih =>
    rw [Flow.walk,List.foldl_cons,Growth.send,law]
    exact ih (ok.feed x).drain (Flow.empty _)

def consume (q : Settings) (ctx : ContextTables) (src : Sources) (ext : Bool)
    (sink : α → LZ.Buffer → α) (acc : α) (parts : List Bytes) : Option α :=
  let r := (Growth.begin q ctx src ext).walk sink acc parts
  if r.2.finish then some r.1 else none

theorem consumer (law : Extends value sink) (q : Settings) (ctx : ContextTables)
    (src : Sources) (ext : Bool) (parts : List Bytes) :
    consume q ctx src ext sink (value []) parts =
      (Resume.decode ctx src ext q.limit parts.flatten).map value := by
  obtain ⟨total,eq,tracks,clear⟩ := delivered law parts (starting q ctx src ext) rfl
  rw [Resume.Cursor.splits,List.nil_append] at tracks
  have final := tracks.finish
  rw [clear,Array.toList_empty,List.append_nil] at final
  dsimp only [consume,Resume.decode]
  rw [← final,eq]
  split <;> rfl

theorem foldPackets (step : α → UInt8 → α) (seed : α) (q : Settings)
    (ctx : ContextTables) (src : Sources) (ext : Bool) (parts : List Bytes) :
    consume q ctx src ext (fun a chunk => chunk.foldl step a) seed parts =
      (Resume.decode ctx src ext q.limit parts.flatten).map (fun ys => ys.foldl step seed) := by
  have law : Extends (fun ys => ys.foldl step seed) (fun a chunk => chunk.foldl step a) := by
    intro history chunk
    simp [List.foldl_append]
  exact consumer law q ctx src ext parts

end RCompress.Brotli.Growth
