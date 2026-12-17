import RCompress.Algorithms.Reservation.CompactStreams

import RCompress.Spec.EchoCut

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Trim
open RCompress.LZ.Reservation.Compact Study

/-- One delivery can contain several complete nonterminal raw blocks. -/
def raw (xs : Bytes) := pack (Echo.sequence 0 xs)

def sample (w : Window) (xs ys : Bytes) : List Bytes :=
  [Echo.begin w xs,raw ys,[3]]

theorem data (e : Environment) (h : History) (ys : Bytes)
    {k : Nat} (fit : h.bytes.size+ys.length ≤ k) :
    (Resume.Cursor.mk (.head e h) []).feed k (raw ys) =
      ⟨.head e (h.put ys),[]⟩ := by
  have path := Echo.segment e 0 ys h
  have aligned := Echo.atBoundary 0 ys (.inr rfl)
  have bound : (Resume.Stage.head e (h.put ys)).demand ≤ k := by
    simpa [Resume.Stage.demand,History.put] using fit
  have done := path.absorb bound [] (by simpa using aligned)
  rw [List.append_nil,Resume.pump_none (by rfl :
    Resume.read (.head e (h.put ys)) [] = none)] at done
  simp only [Resume.Cursor.feed,raw,List.nil_append,unpack_pack,
    align_already (by simpa using aligned : (Echo.sequence 0 ys).length%8 = 0)]
  exact done

theorem ending (e : Environment) (h : History) {k : Nat} (fit : h.bytes.size ≤ k) :
    (Resume.Cursor.mk (.head e h) []).feed k [3] =
      ⟨.done h,List.replicate 6 false⟩ := by
  let tail := List.replicate 6 false
  have head : Resume.read (.head e h) (unpack [3]) =
      some (.payload e h true .done,tail) := rfl
  have last : Resume.read (.payload e h true .done) tail = some (.done h,tail) := rfl
  rw [Resume.Cursor.feed]
  change Resume.pump k (.head e h) (unpack [3]) = _
  rw [Resume.pump_more head fit (by simp [Resume.moves,Resume.Stage.produced,
    Resume.Stage.rank,tail]),Resume.pump_more last fit (by simp [Resume.moves,
      Resume.Stage.produced,Resume.Stage.rank]),Resume.pump_none (by rfl)]

theorem decoded (q : Settings) (ctx : ContextTables) (src : Sources) {w : Window}
    (valid : w.Valid false) {xs : Bytes} (positive : 0 < xs.length) (ys : Bytes)
    (fit : xs.length+ys.length ≤ q.limit) :
    Trim.decode q ctx src false (sample w xs ys) = some (xs++ys) := by
  let e := environment ctx src w
  let h := History.put {} xs
  have fits : h.bytes.size+ys.length ≤ q.limit := by simpa [h,History.put] using fit
  have enough : (h.put ys).bytes.size ≤ q.limit := by simpa [History.put] using fits
  rw [Trim.decodeEq,← Growth.same q ctx src false,Resume.decode,sample,
    List.flatten_cons,List.flatten_cons,List.flatten_singleton,Resume.Cursor.feed_append,
    Echo.arrived ctx src valid positive (by omega),Resume.Cursor.feed_append,data e h ys fits,
    ending _ _ enough]
  simp [Resume.Cursor.finish,Resume.EndFill,h,History.put]

end Trim

end RCompress.Brotli.Growth
