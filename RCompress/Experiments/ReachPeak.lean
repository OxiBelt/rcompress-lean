import RCompress.Experiments.FourCopies

namespace RCompress.Deflate.Streaming
open LZ Wire Live

theorem checkpoint {c : Config} {s : Port} {h xs out : Bytes} {before after : Mode}
    {ts : List Token} (ok : Streaming.Ready c s h)
    (atBoundary : s.mark.cursor = ⟨atBit 0 before,[]⟩)
    (path : Goes c.rule 0 before after (unpack xs) ts)
    (open_ : endFlag after = false) (size : 0 < bound 0 after)
    (legal : Expands (Fused.policy c.window) h ts out) (room : out.length ≤ s.left) :
    ∃ z, feed c s xs = .more out z ∧ z.mark.cursor = ⟨atBit 0 after,[]⟩ ∧
      z.left = s.left-out.length ∧ Streaming.Ready c z (h++out) := by
  have boundary : atBit (0+(unpack xs).length) after = atBit 0 after := by
    rw [atBit,atBit,unpack_length]
    congr 1;omega
  have parserEq := path.finished
  rw [boundary] at parserEq
  have readerEq : (reader c).drain s.context.cursor.state
      (s.context.cursor.pending++unpack xs) = ⟨atBit 0 after,[],ts⟩ := by
    change (reader c).drain s.mark.cursor.state (s.mark.cursor.pending++unpack xs) = _
    rw [atBoundary];exact parserEq
  let t := s.context.tape.append out
  let z : Port := Flow.Context.save ⟨⟨atBit 0 after,[]⟩,t,s.left-out.length⟩
  have runEq : Tape.run c.engine (Fused.policy c.window) s.context.tape s.context.left ts =
      .ok (t,s.left-out.length) := (Tape.run_iff ok.valid.tape).mpr ⟨_,legal,room,rfl,rfl⟩
  have got : feed c s xs = .more out z := by
    rw [feed,Flow.stored ok.valid,Flow.ideal,readerEq,Flow.applyBatch]
    dsimp only
    rw [runEq];dsimp only
    have b : (reader c).done (atBit 0 after) = false := open_
    have enough : [].length (α := Bool) < (reader c).bound (atBit 0 after) := size
    simp only [Flow.classify,b,Bool.false_eq_true,↓reduceIte,enough]
    rw [Flow.close]
    change Flow.Reply.more t.out.toList z = _
    have eq : t.out.toList = out := by unfold t;rw [Tape.out_append];rfl
    rw [eq]
  exact ⟨z,got,Flow.store_eq _,rfl,(ok.continue_ok got).1⟩

namespace Peak

def burst (n : Nat) := List.replicate n (85 : UInt8)
def raw (n : Nat) := preamble ++ burst n ++ [0]

theorem phase_bytes (pos n : Nat) :
    Goes .complete pos state state (unpack (burst n)) (List.replicate (4*n) copy) := by
  induction n generalizing pos with
  | zero =>
    simp [burst,Goes,Machine.Batch.prepend]
  | succ n ih =>
    have eq := (quad pos).trans (ih _)
    rw [burst,List.replicate_succ,unpack_cons,Nat.mul_succ]
    simp only [List.replicate_succ]
    exact eq

theorem expands (h : Bytes) (live : 0 < h.length) (n : Nat) :
    ∃ out, Expands limits h (List.replicate n copy) out ∧ out.length = 258*n := by
  induction n generalizing h with
  | zero => exact ⟨[],.nil _,rfl⟩
  | succ n ih =>
    let part := scalar h 1 258
    have step : Step limits h copy part :=
      ⟨by unfold Range;decide,scalar_length ..,scalar_spec (by decide) live⟩
    obtain ⟨out,ok,len⟩ := ih (h++part) (by simp [part])
    rw [List.replicate_succ]
    exact ⟨_,.cons step ok,by rw [List.length_append,len,Nat.mul_succ,step.size];change 258+_ = _;omega⟩

theorem ending : Goes .complete 0 state .endOfStream [false] [] := by
  have endCode : ItemSpec tables.ll tables.dd none [false] := by
    apply item_encoding.mpr
    constructor
    · change 0 < PrefixCode.width tables.literals 256;decide +kernel
    · change [false] = PrefixCode.word .shorterFirst tables.literals 256
      decide +kernel
  exact hop (a := command true (dynamic tables) none) ⟨_,endCode,rfl⟩

theorem end_packet {s : Port} {h : Bytes} (ok : Streaming.Ready {} s h)
    (pos : s.mark.cursor = ⟨atBit 0 state,[]⟩) :
    feed {} s [0] = .done [] s.left [] := by
  let pad : Bits := List.replicate 7 false
  have stop : (parser .complete).done (atBit (0+[false].length) .endOfStream) = true := rfl
  have eq := ending pad
  rw [Machine.no_read (Machine.terminal stop _)] at eq
  have exact : (reader {}).drain s.context.cursor.state (s.context.cursor.pending++unpack [0]) =
      ⟨atBit 1 .endOfStream,pad,[]⟩ := by
    change (reader {}).drain s.mark.cursor.state (s.mark.cursor.pending++unpack [0]) = _
    rw [pos];exact eq
  have empty : byteTail pad = [] := by simp [byteTail,pad,groups]
  rw [feed,Flow.stored ok.valid,Flow.ideal,exact,Flow.applyBatch]
  simp only [Tape.run,Flow.classify,Flow.close,empty]
  rfl

theorem too_small {p : Limits} {h xs : Bytes} {s : Tape} {ts : List Token} {k : Nat}
    (e : Tape.Engine) (legal : Expands p h ts xs) (ok : s.Holds p.window h) (short : k < xs.length) :
    Tape.run e p s k ts = .error .outputLimit := by
  induction legal generalizing s k with
  | nil => contradiction
  | @cons h t ts a rest step _ ih =>
    rw [Tape.run]
    split
    next room =>
      have yes : Tape.issue e p s t = some (s.append a) :=
        (Tape.issue_iff ok).mpr ⟨_,step,rfl⟩
      rw [yes]
      rw [List.length_append,step.size] at short
      exact ih (ok.append a) (by omega)
    next => rfl

theorem refused (n : Nat) (pos : 0 < n) :
    ∃ s, feed {} (Streaming.start {} [] (1032*n)) preamble = .more [65] s ∧
      feed {} s (burst n) = .error .outputLimit := by
  obtain ⟨s,got,mark,credit,ready⟩ := checkpoint (start_ok {} [] (1032*n))
    (before := .entry) (Flow.store_eq _) entered rfl (by decide)
    (literals _ _ [65]) (by change 1 ≤ 1032*n;omega)
  obtain ⟨out,legal,len⟩ := expands [65] (by decide) (4*n)
  change s.left = 1032*n-1 at credit
  have fail := too_small (k := s.left) Tape.splitEngine legal ready.valid.tape (by omega)
  have eq : (reader {}).drain s.context.cursor.state (s.context.cursor.pending++unpack (burst n)) =
      ⟨atBit (0+(unpack (burst n)).length) state,[],List.replicate (4*n) copy⟩ := by
    change (reader {}).drain s.mark.cursor.state (s.mark.cursor.pending++unpack (burst n)) = _
    rw [mark];exact (phase_bytes 0 n).finished
  refine ⟨s,got,?_⟩
  rw [feed,Flow.stored ready.valid,Flow.ideal,eq,Flow.applyBatch]
  change Flow.close (match Tape.run Tape.splitEngine limits s.context.tape s.left
      (List.replicate (4*n) copy) with
    | .error err => .error (Flow.failed err)
    | .ok (t,k) => Flow.classify (reader {})
      ⟨atBit (0+(unpack (burst n)).length) state,[],List.replicate (4*n) copy⟩ t k) = _
  rw [fail];rfl

theorem tight (n : Nat) :
    ∃ s t out, feed {} (Streaming.start {} [] (1+1032*n)) preamble = .more [65] s ∧
      feed {} s (burst n) = .more out t ∧ out.length = 1032*(burst n).length ∧
      Streaming.Ready {} s [65] ∧ t.left = 0 ∧ feed {} t [0] = .done [] 0 [] := by
  have first := checkpoint (start_ok {} [] (1+1032*n))
    (before := .entry) (Flow.store_eq _) entered rfl (by decide)
    (literals _ _ [65]) (by change 1 ≤ 1+1032*n;omega)
  obtain ⟨s,got,mark,credit,ready⟩ := first
  obtain ⟨out,legal,len⟩ := expands [65] (by decide) (4*n)
  have cap : out.length = s.left := by
    change s.left = 1+1032*n-1 at credit
    omega
  obtain ⟨t,hit,loc,left,valid⟩ := checkpoint ready mark (phase_bytes 0 n) rfl (by decide)
    legal (Nat.le_of_eq cap)
  have zero : t.left = 0 := by omega
  exact ⟨s,t,out,got,hit,by rw [burst,List.length_replicate];omega,ready,zero,by
    rw [end_packet valid loc,zero]⟩

theorem complete (n : Nat) :
    ∃ out, inflate (1+1032*n) (raw n) = some out ∧ out.length = 1+1032*n := by
  obtain ⟨s,t,out,first,next,size,_,_,last⟩ := tight n
  let chunks : List Flow.Chunk := [{input := preamble},{input := burst n},{input := [0]}]
  have input : chunks.flatMap Flow.Chunk.input = raw n := by simp [chunks,raw]
  have stream : receive {} [] (1+1032*n) chunks = .done ([65]++out) 0 [] := by
    unfold feed at first next last
    simp only [receive,chunks,Flow.receive,first,next,last,Flow.Reply.prepend,
      List.flatMap_nil,List.append_nil]
  have read := composed {} [] (1+1032*n) chunks
  rw [input,stream,Flow.Reply.extract] at read
  change some ([65]++out,[]) = readStream .complete 32768 [] (1+1032*n) (raw n) at read
  refine ⟨[65]++out,?_,?_⟩
  · rw [inflate,← read];rfl
  · simp [size,burst,Nat.add_comm]

end Peak
end RCompress.Deflate.Streaming
