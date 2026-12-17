import RCompress.Algorithms.Reservation.CompactExamples

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Trim
open RCompress.LZ.Reservation.Compact Study

def observations (w n : Nat) : List Event :=
  [⟨.live w,0,w,0,false⟩,⟨.live w,w,n,0,false⟩,⟨.closed,w+n,0,6,true⟩]

theorem shape (q : Settings) (ctx : ContextTables) (src : Sources) {w : Window}
    (valid : w.Valid false) (lo : 2 ≤ w.size) {xs : Bytes} (len : xs.length = w.size)
    (ys : Bytes) (fit : w.size+ys.length ≤ q.limit) :
    (meter q ctx src false (sample w xs ys)).rows =
      (observations w.size ys.length).map (fun e => (e,predict q e)) := by
  let e := environment ctx src w
  let h := History.put {} xs
  have capacityEq : capacity e = w.size := Nat.max_eq_right lo
  have size : h.bytes.size = w.size := by simp [h,History.put,len]
  have fits : h.bytes.size+ys.length ≤ q.limit := by omega
  have more : (h.put ys).bytes.size = w.size + ys.length := by simp [History.put,size]
  have enough : (h.put ys).bytes.size ≤ q.limit := by omega
  rw [(instrument ..).2,Study.exact,Study.fresh,sample,Study.events,
    Echo.arrived ctx src valid (by omega : 0 < xs.length) (by omega),
    Study.events,data e h ys fits,Study.events,ending _ _ enough,Study.events]
  congr 1
  change [Study.reference 0 ⟨.head e h,[]⟩,
    Study.reference h.bytes.size ⟨.head e (h.put ys),[]⟩,
    Study.reference (h.put ys).bytes.size ⟨.done (h.put ys),List.replicate 6 false⟩] = _
  simp [Study.reference,referencePhase,capacityEq,observations,Resume.Stage.produced,
    Resume.Cursor.finish,Resume.EndFill,size,more]

end Trim

end RCompress.Brotli.Growth
