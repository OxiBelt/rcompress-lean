import RCompress.Formats.Deflate.PacketDecoder

namespace RCompress.LZ.Flow
open Wire

variable {σ : Type} {m : Machine σ Token} {p : Limits} {s t : Port σ Ring}
  {e : Tape.Engine} {h out xs tail : Bytes} {width k : Nat}

theorem closed (ok : Live m p s h) (hit : packet m e p width s xs = .done out k tail) :
    ∃ ts, m.reference s.mark.cursor xs = .done ts tail ∧ Expands p h ts out ∧
      out.length + k = s.left := by
  rw [stored ok,ideal,applyBatch] at hit
  split at hit
  · contradiction
  next u left yes =>
    rw [classify] at hit
    split at hit
    next final =>
      rw [close] at hit
      cases hit
      obtain ⟨part,legal,le,rfl,rfl⟩ := (Tape.run_iff ok.tape).mp yes
      rw [Tape.out_append]
      change ∃ ts, _ ∧ Expands p h ts part ∧ part.length+(s.left-part.length) = s.left
      refine ⟨_,?_,legal,Nat.add_sub_of_le le⟩
      change m.done (m.drain s.mark.cursor.state (s.mark.cursor.pending++unpack xs)).state = true at final
      rw [Machine.reference,Machine.finish,ite_eq_left final]
      rfl
    next => split at hit <;> contradiction

theorem kept (ok : Live m p s h) (hit : packet m e p width s xs = .more out t) :
    ∃ ts, m.reference s.mark.cursor xs = .more ts t.mark.cursor ∧ Expands p h ts out := by
  rw [stored ok] at hit
  cases got : ideal m e p s.context xs with
  | more next =>
    rw [got,close] at hit
    cases hit
    obtain ⟨_,ts,read,run⟩ := waiting got
    obtain ⟨part,legal,_,eq,_⟩ := (Tape.run_iff ok.tape).mp run
    refine ⟨ts,?_,?_⟩
    · simp only [Context.save,store_eq];exact read
    · rw [eq,Tape.out_append];exact legal
  | _ => rw [got] at hit;contradiction

theorem batch_bound (ok : m.Ready s.mark.cursor) (small : m.Fits) (width : Nat) (xs : Bytes) :
    let c := s.mark.cursor
    let head := xs.take (Machine.amount width c)
    let v := m.drain c.state ((Machine.store c).extend head).bits
    v.output.length ≤ 64 ∧ ((Machine.store c).extend head).data < 2^64 := by
  have amount := m.packed_size ok small width xs
  dsimp only
  refine ⟨?_,amount.2.2⟩
  let data := (Machine.store s.mark.cursor).extend (xs.take (Machine.amount width s.mark.cursor))
  have h := (m.drained s.mark.cursor.state data.bits).2
  rw [Reservoir.bits,low_length] at h
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) h) amount.2.1

end RCompress.LZ.Flow

namespace RCompress.Deflate.Streaming
open Wire LZ

structure Ready (c : Config) (s : Port) (h : Bytes) : Prop where
  valid : Flow.Live (reader c) (Fused.policy c.window) s h
  control : Live.Bounded c.rule s.mark.state

variable {c : Config} {s t : Port} {h out xs tail : Bytes} {k : Nat}

theorem start_ok (c : Config) (h : Bytes) (k : Nat) : Ready c (start c h k) h :=
  ⟨opened ..,Live.bounded_start _⟩

theorem Ready.bounds (ok : Ready c s h) :
    s.mark.held.size ≤ 56 ∧ s.mark.held.data < 2^56 ∧
    s.history.cells.size ≤ 32768 ∧ s.history.used ≤ 32768 ∧ s.mark.state.phase < 8 := by
  have le := Machine.pending (Live.fits_parser c.rule) ok.valid.ready
  change s.mark.held.bits.length ≤ 56 at le
  rw [Reservoir.bits,low_length] at le
  have hi := ok.valid.prior.capacity
  have used := ok.valid.prior.used
  simp only [Fused.policy] at hi used
  exact ⟨le,Nat.lt_of_lt_of_le ok.valid.valid (Nat.pow_le_pow_right (by decide) le),
    by omega,by omega,ok.control.1⟩

theorem Ready.continue_ok (ok : Ready c s h) (got : feed c s xs = .more out t) :
    Ready c t (h++out) ∧ t.left+out.length = s.left ∧ out.length ≤ 2064*xs.length := by
  obtain ⟨live,balance,le⟩ := Flow.next_live ok.valid got
  obtain ⟨_,hit,_⟩ := Flow.kept ok.valid got
  have valid := Machine.Invariant.waiting (Live.bounded c.rule) (c := s.mark.cursor)
    (d := t.mark.cursor) ok.control hit
  change out.length ≤ 8*xs.length*258 at le
  exact ⟨⟨live,valid⟩,balance,by omega⟩

theorem Ready.done (ok : Ready c s h) (got : feed c s xs = .done out k tail) :
    out.length+k = s.left ∧ out.length ≤ 2064*xs.length ∧ tail.length < xs.length := by
  obtain ⟨ts,hit,exp,balance⟩ := Flow.closed ok.valid got
  have smaller := Machine.suffix_bytes ok.valid.ready hit
  have length := (reader c).accounting s.mark.state (s.mark.held.bits++unpack xs)
  have count := Machine.new_steps ok.valid.ready (unpack xs)
  rw [unpack_length] at count
  have limit : ts.length ≤ 8*xs.length := by
    rw [Machine.reference,Machine.finish] at hit
    split at hit
    · injection hit with eq _
      rw [← eq]
      exact Nat.le_trans length.1 count
    split at hit <;> contradiction
  have bound : out.length ≤ ts.length*258 := exp.bound
  exact ⟨balance,by omega,smaller⟩

end RCompress.Deflate.Streaming
