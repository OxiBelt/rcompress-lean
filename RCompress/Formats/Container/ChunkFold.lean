import RCompress.Formats.Container.ChunkFeed

namespace RCompress.Wire

/-- Input completion is explicit. A temporary packet boundary leaves
    the phase untouched. A failed step has no valid continuation. -/
structure Consumer (σ α : Type) where
  step : σ → UInt8 → Option σ
  close : σ → Option α

namespace Consumer

variable {σ α : Type}

def offer (p : Consumer σ α) (s : σ) (xs : Bytes) := xs.foldlM p.step s
def many (p : Consumer σ α) (s : σ) (packets : List Bytes) := packets.foldlM p.offer s
def finish (p : Consumer σ α) (s : σ) (xs : Bytes) := (p.offer s xs).bind p.close
def endPackets (p : Consumer σ α) (s : σ) (packets : List Bytes) :=
  (p.many s packets).bind p.close

theorem append (p : Consumer σ α) (s : σ) (xs ys : Bytes) :
    p.offer s (xs++ys) = (p.offer s xs).bind (fun t => p.offer t ys) :=
  List.foldlM_append

theorem resume (p : Consumer σ α) (s : σ) (xs ys : Bytes) :
    p.finish s (xs++ys) = (p.offer s xs).bind (fun t => p.finish t ys) := by
  rw [finish,append,Option.bind_assoc];rfl

theorem packets (p : Consumer σ α) (s : σ) (parts : List Bytes) :
    p.many s parts = p.offer s parts.flatten := by
  induction parts generalizing s with
  | nil => rfl
  | cons a rest ih =>
    rw [many,List.foldlM_cons,List.flatten_cons,append]
    simp only [Option.bind_eq_bind]
    change (p.offer s a).bind (fun t => p.many t rest) = _
    simp only [ih]

theorem regroup (p : Consumer σ α) (s : σ) (parts : List Bytes) :
    p.endPackets s parts = p.finish s parts.flatten := by
  rw [endPackets,packets];rfl

theorem first (p : Consumer σ α) (s : σ) (b : UInt8) (xs : Bytes) :
    p.finish s (b::xs) = (p.step s b).bind (fun t => p.finish t xs) := by
  rw [finish,offer,List.foldlM_cons,Option.bind_eq_bind,Option.bind_assoc];rfl

end Consumer
end RCompress.Wire

namespace RCompress.Wire.Words

inductive Mode (σ τ : Type) where
  | boundary (s : τ)
  | inside (s : τ) (partialState : σ)

variable {σ τ α : Type}

abbrev Push (τ α : Type) := τ → α → Option τ

def dispatch (push : Push τ α) (s : τ) : Gate σ α → Option (Mode σ τ)
  | .need t => some (.inside s t)
  | .accept x => (push s x).map Mode.boundary
  | .reject => none

def consume (p : Scanner σ α) (push : Push τ α) : Consumer (Mode σ τ) τ where
  step mode b := match mode with
    | .boundary s => match p.start with
      | .need t => dispatch push s (p.next t b)
      | _ => none
    | .inside s t => dispatch push s (p.next t b)
  close mode := match mode with
    | .boundary s => some s
    | .inside .. => none

def run (p : Scanner σ α) (push : Push τ α) (s : τ) (xs : Bytes) :=
  (consume p push).finish (.boundary s) xs

end RCompress.Wire.Words

namespace RCompress.Wire.Words

variable {σ τ α : Type} {p : Scanner σ α} {seed : σ}

/-- Finish from an arbitrary in-flight gate. On acceptance the push
    runs exactly once, before processing the unconsumed suffix. -/
theorem transfer (p : Scanner σ α) (push : Push τ α) (s : τ) (g : Gate σ α) (xs : Bytes) :
    (dispatch push s g).bind (fun z => (consume p push).finish z xs) =
    (p.fromState g xs).bind (fun (x,r) => (push s x).bind (fun t => run p push t r)) := by
  induction xs generalizing g with
  | nil =>
    cases g with
    | need | reject => rfl
    | accept x => cases e : push s x <;> simp [dispatch,e,Scanner.accept_eq] <;> rfl
  | cons b bs ih =>
    cases g with
    | need t =>
      rw [dispatch,Option.bind_some,Consumer.first,Scanner.need_eq]
      exact ih _
    | reject => rfl
    | accept x => cases e : push s x <;> simp [dispatch,e,Scanner.accept_eq] <;> rfl

theorem first (start : p.start = .need seed) (push : Push τ α)
    (s : τ) (xs : Bytes) (ne : xs ≠ []) :
    run p push s xs = (p.read xs).bind
      (fun (x,r) => (push s x).bind (fun t => run p push t r)) := by
  cases xs with
  | nil => contradiction
  | cons b bs =>
    rw [run,Consumer.first,Scanner.read,start,Scanner.need_eq]
    rw [show (consume p push).step (.boundary s) b = dispatch push s (p.next seed b) by
      simp [consume,start]]
    exact transfer p push s (p.next seed b) bs

theorem first_iff {push : Push τ α} {s t : τ} {xs : Bytes}
    (start : p.start = .need seed) (ne : xs ≠ []) :
    run p push s xs = some t ↔ ∃ x r v, p.read xs = some (x,r) ∧
      push s x = some v ∧ run p push v r = some t := by
  rw [first start push s xs ne]
  constructor
  · intro ok
    obtain ⟨⟨x,r⟩,read,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,take,last⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨x,r,v,read,take,last⟩
  · rintro ⟨x,r,v,hit,take,last⟩
    simp [hit,take,last]

end RCompress.Wire.Words

namespace RCompress.Wire.Words
open ByteGrammar

variable {σ τ α : Type} {p : Scanner σ α} {seed : σ}
  {g : ByteGrammar α} {allowed : α → Prop} {push : Push τ α} {xs : Bytes} {s t : τ}

def Models (p : Scanner σ α) (g : ByteGrammar α) (allowed : α → Prop) : Prop :=
  ∀ ys x r, p.read ys = some (x,r) ↔ allowed x ∧ ∃ a, g.accepts x a ∧ ys = a++r

theorem progress (start : p.start = .need seed) (law : Models p g allowed)
    {x : α} (ok : allowed x) (raw : g.accepts x xs) : xs ≠ [] := by
  rintro rfl
  have h : p.read [] = some (x,[]) := (law ..).mpr ⟨ok,_,raw,rfl⟩
  rw [Scanner.read,start] at h
  contradiction

theorem sound (start : p.start = .need seed) (law : Models p g allowed)
    {xs : Bytes} {s : τ} (hit : run p push s xs = some t) :
    ∃ cs, Sequence g cs xs ∧ (∀ x ∈ cs, allowed x) ∧ cs.foldlM push s = some t := by
  by_cases empty : xs = []
  · subst xs
    exact ⟨[],.nil,by simp,hit⟩
  obtain ⟨x,r,v,read,take,last⟩ := (first_iff start empty).mp hit
  obtain ⟨yes,a,h,eq⟩ := (law ..).mp read
  have lt : r.length < xs.length := by
    have := List.length_pos_iff.mpr (progress start law yes h)
    rw [eq,List.length_append];omega
  obtain ⟨cs,seq,good,folded⟩ := sound start law last
  rw [eq]
  exact ⟨x::cs,.cons h seq,List.forall_mem_cons.mpr ⟨yes,good⟩,by simp [take,folded]⟩
termination_by xs.length

theorem complete (start : p.start = .need seed) (law : Models p g allowed)
    {cs : List α} (seq : Sequence g cs xs) (good : ∀ x ∈ cs, allowed x)
    (folded : cs.foldlM push s = some t) : run p push s xs = some t := by
  induction seq generalizing s with
  | nil => exact folded
  | @cons x a vs b raw more ih =>
    obtain ⟨yes,rest⟩ := List.forall_mem_cons.mp good
    have ne : a++b ≠ [] := by simp [progress start law yes raw]
    rw [List.foldlM_cons] at folded
    obtain ⟨v,take,tail⟩ := Option.bind_eq_some_iff.mp folded
    exact (first_iff start ne).mpr
      ⟨x,b,v,(law ..).mpr ⟨yes,_,raw,rfl⟩,take,ih rest tail⟩

theorem series (start : p.start = .need seed) (law : Models p g allowed) :
    run p push s xs = some t ↔
      ∃ cs, Sequence g cs xs ∧ (∀ x ∈ cs, allowed x) ∧ cs.foldlM push s = some t := by
  exact ⟨sound start law,fun ⟨_,seq,good,folded⟩ => complete start law seq good folded⟩

end RCompress.Wire.Words

namespace RCompress.Container.Stream
open Wire

variable {τ : Type}

abbrev Handler (τ : Type) := Words.Push τ Located
abbrev Cursor (τ : Type) := Nat × τ
abbrev Delivery (cap : Nat) (τ : Type) := Words.Mode (Phase cap) (Cursor τ)

def advance (push : Handler τ) (s : Cursor τ) (c : Chunk) : Option (Cursor τ) :=
  (push s.2 ⟨s.1,c⟩).map (s.1+c.size,·)

def delivery (cap : Nat) (push : Handler τ) : Consumer (Delivery cap τ) (Cursor τ) :=
  Words.consume (chunk cap) (advance push)

def send (cap : Nat) (push : Handler τ) (base : Nat) (s : τ) (xs : Bytes) :=
  (delivery cap push).finish (.boundary (base,s)) xs

end RCompress.Container.Stream

namespace RCompress.Container.Stream
open Wire

variable {cap : Nat} {τ : Type} {s t : τ} {push : Handler τ} {xs : Bytes}
  {base endPos : Nat}

theorem words (cap : Nat) :
    Words.Models (chunk cap) Chunk.parser (fun c => c.payloadSize ≤ cap) := by
  intro ys c r
  simp only [chunk_iff,Chunk.parser_iff]

theorem locate_fold (cs : List Chunk) (base : Nat) (s : τ) (push : Handler τ) :
    cs.foldlM (advance push) (base,s) =
      ((locate base cs).foldlM push s).map (endOffset base cs,·) := by
  induction cs generalizing base s with
  | nil => simp [locate,endOffset]
  | cons c cs ih =>
    rw [List.foldlM_cons,locate,List.foldlM_cons,advance]
    cases e : push s ⟨base,c⟩ with
    | none => rfl
    | some v => simp [ih,endOffset,Nat.add_assoc]

def Admitted (cap : Nat) (cs : List Chunk) := ∀ c ∈ cs, c.payloadSize ≤ cap

theorem send_iff :
    send cap push base s xs = some (endPos,t) ↔
      endPos = base+xs.length ∧ ∃ cs, ByteGrammar.Sequence Chunk.parser cs xs ∧
        Admitted cap cs ∧ (locate base cs).foldlM push s = some t := by
  have start : (chunk cap).start = .need (.inl 1) := rfl
  change Words.run (chunk cap) (advance push) (base,s) xs = _ ↔ _
  rw [Words.series start (words cap)]
  constructor
  · rintro ⟨cs,seq,good,h⟩
    rw [locate_fold,Option.map_eq_some_iff] at h
    obtain ⟨_,out,eq⟩ := h
    cases eq
    exact ⟨by rw [endOffset,actual_size seq],cs,seq,good,out⟩
  · rintro ⟨rfl,cs,seq,good,h⟩
    exact ⟨cs,seq,good,by rw [locate_fold,h,endOffset,actual_size seq];rfl⟩

theorem unrestricted {cs : List Chunk} (seq : ByteGrammar.Sequence Chunk.parser cs xs) :
    Admitted full cs := by
  induction seq with
  | nil => simp [Admitted]
  | cons h _ ih =>
    have := (Chunk.parser_iff.mp h).bounds.1
    exact List.forall_mem_cons.mpr ⟨by unfold full;omega,ih⟩

theorem packet_order {parts : List Bytes} :
    (delivery full push).endPackets (.boundary (base,s)) parts = some (endPos,t) ↔
      endPos = base+parts.flatten.length ∧ ∃ cs,
        ByteGrammar.Sequence Chunk.parser cs parts.flatten ∧
        (locate base cs).foldlM push s = some t := by
  rw [Consumer.regroup]
  change send .. = _ ↔ _
  rw [send_iff]
  exact and_congr_right fun _ => exists_congr fun _ => and_congr_right fun seq =>
    and_iff_right (unrestricted seq)

end RCompress.Container.Stream

namespace RCompress.Container.Stream.Runs
open Wire Experiments.Box

def record (limit : Nat) : Handler (List Located) := fun rev p =>
  if p.offset ≤ limit then some (p::rev) else none

def spec (cap base limit : Nat) (xs : Bytes) : Option (Cursor (List Located)) := do
  let cs ← ByteGrammar.series Chunk.parser xs
  let zs := locate base cs
  if zs.all (fun z => z.offset ≤ limit && z.chunk.payloadSize ≤ cap) then
    return (base+xs.length,zs.reverse)
  else none

def inputs : List (String × Bytes) :=
  let tags := syntaxPieces.flatMap Chunk.put
  [("empty",[]),("all-tags",tags),("last-short",tags.take (tags.length-1)),
   ("zeros",List.replicate 64 0),("repeated",List.replicate 10 (redundant.drop 5) |>.flatten),
   ("shift",List.replicate 8 128 ++ [0,0,0]),
   ("bad-after",tags++[2,0,9]),("unfinished",tags++[128])]

def pump (cap base limit : Nat) (packets : List Bytes) :=
  (delivery cap (record limit)).endPackets (.boundary (base,[])) packets

end RCompress.Container.Stream.Runs
