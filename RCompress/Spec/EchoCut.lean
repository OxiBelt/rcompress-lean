import RCompress.Formats.Brotli.EchoWire
import RCompress.Pipeline.RollingPreview

namespace RCompress.Brotli.Rolling.Echo
open Wire Resume

theorem segment (e : Environment) (pos : Nat) (xs : Bytes) (h : History) :
    Trace pos (.head e h) (.head e (h.put xs)) (sequence pos xs) := by
  rw [sequence]
  split
  next stop =>
    subst xs
    have eq : h.put [] = h := by simp [History.put]
    rw [eq];exact .nil
  next more =>
    have posLen := List.length_pos_iff.mpr more
    let x := xs.take 65536
    let rest := xs.drop 65536
    have hi : x.length ≤ 65536 := by simp [x];omega
    have lo : 0 < x.length := by simp [x];omega
    have hd := smallRaw_read lo hi
    let head := smallRaw x.length
    let bytes := List.replicate (padding (pos+20)) false ++ unpack x
    have size : head.length = 20 := by simp [head,smallRaw]
    have whole : rawBlock pos x = head ++ bytes := rfl
    have raw : (alignedLiteral (pos+head.length) x.length).accepts x bytes := by
      rw [size];exact ⟨rfl,rfl⟩
    have tail := segment e (pos+(rawBlock pos x).length) rest (h.put x)
    have placed : (h.put x).put rest = h.put xs := by
      rw [put_append];simp [x,rest]
    rw [placed,whole,List.length_append,← Nat.add_assoc] at tail
    have built := Trace.next (Step.head (e := e) (h := h) (pos := pos) hd)
      (Trace.next (Step.raw (last := false) raw) tail)
    rw [← List.append_assoc] at built
    simpa only [List.length_append,← Nat.add_assoc,rawBlock,bytes,head,x,rest] using built
termination_by xs.length
decreasing_by rw [List.length_drop];omega

theorem arrived (ctx : ContextTables) (src : Sources) {w : Window} (valid : w.Valid false)
    {xs : Bytes} (lo : 0 < xs.length) {k : Nat} (fits : xs.length ≤ k) :
    (Resume.start ctx src false).feed k (begin w xs) =
      ⟨.head (environment ctx src w) (History.put {} xs),[]⟩ := by
  have windowHit := window_read valid []
  rw [List.append_nil] at windowHit
  let e := environment ctx src w
  have fragment := segment e (0+w.wire.length) xs {}
  have trace := Trace.next (Step.init (pos := 0) (accept_of_run windowHit)) fragment
  rw [Nat.zero_add] at trace
  have aligned : (w.wire ++ sequence w.wire.length xs).length%8 = 0 := by
    rw [List.length_append];exact atBoundary _ _ (.inl lo)
  have done := trace.absorb (k := k) (by simpa [Stage.demand,History.put]) [] (by simpa using aligned)
  rw [List.append_nil,Resume.pump_none (by rfl : Resume.read (.head e (History.put {} xs)) [] = none)] at done
  rw [Resume.Cursor.feed,begin,unpack_pack,align_already aligned]
  exact done

theorem stored {u : State} {e : Environment} {xs : Bytes}
    (ok : Rel [] u (.head e (History.put {} xs))) (hi : xs.length ≤ e.window) :
    u.drain.stored.tape.base.cells.size = xs.length ∧
      u.drain.stored.tape.base.retained = xs := by
  have cap : xs.length ≤ capacity e := Nat.le_trans hi (Nat.le_max_right ..)
  cases ok with
  | head v =>
    have seen := v.emit.1.1.1
    have data : _ := v.1.2
    simp [History.put] at data
    have kept := seen.retained
    simp only [List.nil_append,← data,Nat.min_eq_right cap] at kept
    refine ⟨?_,?_⟩
    · have sz := v.space.2.1
      simpa [State.drain,State.stored,History.put,Nat.min_eq_right cap] using sz
    · simpa [State.drain,State.stored,LZ.retain] using kept

theorem exactStorage (ctx : ContextTables) (src : Sources) {w : Window} (valid : w.Valid false)
    {xs : Bytes} (lo : 0 < xs.length) (hi : xs.length ≤ w.size) {k : Nat} (fits : xs.length ≤ k) :
    let c := (Rolling.start ctx src false).feed k (begin w xs)
    c.out.toList = xs ∧ c.suffix = [] ∧
      c.drain.state.stored.tape.base.cells.size = xs.length ∧
      c.drain.state.stored.tape.base.retained = xs := by
  rw [← optimized]
  have h := (begin_ok ctx src false k).receive k (begin w xs)
  rw [← Resume.Cursor.feed_append,List.nil_append,arrived ctx src valid lo fits] at h
  have got := h.bytes.symm
  simp [Stage.buffer,History.put] at got
  exact ⟨got,h.2,stored h.1 hi⟩

end RCompress.Brotli.Rolling.Echo
