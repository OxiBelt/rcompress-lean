import RCompress.Formats.Container.PaddingLengths

namespace RCompress.Container.Pad.Exchange
open Wire RCompress.Container.Stream

variable {τ : Type} {cap : Nat} {bs : Bytes} {c : Chunk}

theorem leading (push : Handler τ) (base : Nat) (z : τ) (tail : Bytes)
    (raw : Chunk.Word c bs) (fits : c.payloadSize ≤ cap) :
    send cap push base z (bs++tail) =
      (push z ⟨base,c⟩).bind (fun v => send cap push (base+bs.length) v tail) := by
  have pos : bs++tail ≠ [] := by
    intro h
    have := raw.bounds
    have len := congrArg List.length h
    rw [List.length_append,raw.length,List.length_nil] at len
    omega
  have head : (Stream.chunk cap).read (bs++tail) = some (c,tail) :=
    (Stream.words cap _ _ _).mpr ⟨fits,_,Chunk.parser_iff.mpr raw,rfl⟩
  have start : (Stream.chunk cap).start = .need (.inl 1) := rfl
  change Words.run (Stream.chunk cap) (advance push) (base,z) (bs++tail) = _
  rw [Words.first start _ _ _ pos,head,Option.bind_some,raw.length]
  simp only [Stream.advance]
  cases push z ⟨base,c⟩ <;> rfl

structure Law (push : Handler τ) where
  effect : τ → Option τ
  pad : ∀ z b field n, push z ⟨b,⟨field,n,.padding n⟩⟩ = effect z
  twice : ∀ z, (effect z).bind effect = effect z

def Same (cap : Nat) (a b : Bytes) :=
  ∀ {τ : Type} (push : Handler τ), Law push → ∀ base z tail,
    send cap push base z (a++tail) = send cap push base z (b++tail)

variable {a b d : Bytes}

theorem refl (cap : Nat) (a : Bytes) : Same cap a a := by intro _ _ _ _ _ _;rfl

theorem thenDo (h : Same cap a b) (g : Same cap b d) : Same cap a d := by
  intro τ push law i z tail
  exact (h push law i z tail).trans (g push law i z tail)

theorem suffix (h : Same cap a b) (tail : Bytes) : Same cap (a++tail) (b++tail) := by
  intro τ push law i z endAt
  rw [List.append_assoc,List.append_assoc,h push law]

theorem before (raw : Chunk.Word c bs) (fits : c.payloadSize ≤ cap)
    (h : Same cap a b) : Same cap (bs++a) (bs++b) := by
  intro τ push law i z tail
  rw [List.append_assoc,List.append_assoc,leading push i z _ raw fits,leading push i z _ raw fits]
  cases push z ⟨i,c⟩ with
  | none => rfl
  | some x => exact h push law _ _ _

end RCompress.Container.Pad.Exchange

namespace RCompress.Container.Pad.Exchange
open Wire RCompress.Container.Stream

inductive Pads (cap : Nat) : Bytes → Prop where
  | one {bs field n} : Chunk.Word ⟨field,n,.padding n⟩ bs → n ≤ cap → Pads cap bs
  | join {a b} : Pads cap a → Pads cap b → Pads cap (a++b)

variable {τ : Type} {cap : Nat} {a b : Bytes}

theorem effects {push : Handler τ} (law : Law push) (base : Nat) (z : τ)
    (tail : Bytes) (ok : Pads cap a) :
    send cap push base z (a++tail) =
      (law.effect z).bind (fun u => send cap push (base+a.length) u tail) := by
  induction ok generalizing base z tail with
  | one raw le => rw [leading push base z _ raw le,law.pad]
  | @join a b _ _ left right =>
    rw [List.append_assoc,left,List.length_append,← Nat.add_assoc]
    have twice := law.twice z
    conv => rhs;lhs;rw [← twice]
    rw [Option.bind_assoc]
    cases law.effect z with
    | none => rfl
    | some y => exact right _ y _

theorem exchange (left : Pads cap a) (right : Pads cap b) (size : a.length = b.length) :
    Same cap a b := by
  intro τ push law i z tail
  rw [effects law i z _ left,effects law i z _ right,size]

theorem chosen {t k : Nat} (ok : Budget.Fits t cap k) : Pads cap (Budget.put t k) := by
  obtain ⟨raw,_,fits⟩ := Budget.emit ok
  exact .one (Chunk.parser_iff.mp raw) fits

theorem exact {t : Nat} (lo : 0 < t) (hi : t ≤ 2^63+8) (fits : payload t ≤ cap) :
    Pads cap (put t) := .one (Chunk.parser_iff.mp (written lo hi).1) fits

theorem zeroes (n : Nat) (pos : 0 < n) : Pads cap (List.replicate n 0) := by
  have one : Pads cap [0] := .one (field := [0]) (n := 0)
    (by exact ⟨⟨Varint.Spells.stop 0 (by decide),by decide⟩,[],.padding 0,rfl,rfl⟩) (Nat.zero_le _)
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact one
    | succ n => rw [List.replicate_succ];exact .join one (ih (by omega))

end RCompress.Container.Pad.Exchange

namespace RCompress.Container.Pad.Exchange
open Wire RCompress.Container.Stream

def zero : Located := ⟨0,⟨[0],0,.padding 0⟩⟩

theorem uniform (p : Profile) (z : LayoutState) (i : Nat) (bs : Bytes) (n : Nat) :
    LayoutState.step p z ⟨i,⟨bs,n,.padding n⟩⟩ = LayoutState.step p z zero := by
  cases z with
  | compact => rfl
  | extended k t d =>
    cases t with
    | mk foot echo => cases foot <;> rfl

theorem repeat_pad (p : Profile) (z : LayoutState) :
    LayoutState.step p (LayoutState.step p z zero) zero = LayoutState.step p z zero := by
  cases z with
  | compact => rfl
  | extended k t d =>
    cases t with
    | mk foot echo =>
      cases foot with
      | absent | invalid => cases echo <;> rfl
      | final f =>
        cases p with
        | mk c pad => cases pad <;> cases echo <;> rfl

theorem retain (p : Profile) (z w : LayoutState) (ok : LayoutState.attempt p z zero = some w) :
    LayoutState.attempt p w zero = some w := by
  rw [LayoutState.attempt] at ok
  split at ok
  · contradiction
  next live =>
    cases ok
    rw [LayoutState.attempt,repeat_pad]
    exact ite_eq_right live

def checked (p : Profile) {τ α : Type} (h : Sink τ α)
    (stable : ∀ z i bs n, h.push z ⟨i,⟨bs,n,.padding n⟩⟩ = some z) :
    Law (h.checked p).push where
  effect s := (LayoutState.attempt p s.1 zero).map (·,s.2)
  pad := by
    rintro ⟨z,u⟩ i bs n
    simp only [Sink.checked,LayoutState.attempt,uniform,stable]
    split <;> rfl
  twice := by
    rintro ⟨z,u⟩
    simp only
    cases h : LayoutState.attempt p z zero with
    | none => rfl
    | some w =>
      simp only [Option.map_some,Option.bind_some,retain p z w h]

def driver (p : Policy) (s : Brotli.Standard) (k : Nat) :
    Law (Extraction.driver p s k).push :=
  checked _ _ (by rintro ⟨m,j⟩ _ _ _;rfl)

end RCompress.Container.Pad.Exchange

namespace RCompress.Container.Pad.Exchange
open Wire RCompress.Container.Stream

variable {cap : Nat} {a b : Bytes}

def openBytes (flag : UInt8) (data : Bytes) := Frame.signature ++ flag::data

theorem frame {τ α : Type} (sink : Sink τ α) (law : Law sink.push)
    (eq : Same cap a b) (flag : UInt8) (tail : Bytes) :
    sink.packets cap [openBytes flag a,tail] = sink.packets cap [openBytes flag b,tail] := by
  simp only [Sink.packets,Consumer.regroup,List.flatten_cons,List.flatten_nil,List.append_nil,
    openBytes,List.append_assoc,List.cons_append]
  apply Option.ext
  intro y
  rw [Sink.head_iff,Sink.head_iff]
  simp only [List.append_right_inj,List.cons.injEq]
  constructor
  · rintro ⟨v,rest,z,i,t,ok,⟨rfl,rfl⟩,first,process,close⟩
    exact ⟨_,_,_,_,_,ok,⟨rfl,rfl⟩,first,(eq _ law 5 z tail).symm.trans process,close⟩
  · rintro ⟨v,rest,z,i,t,ok,⟨rfl,rfl⟩,first,process,close⟩
    exact ⟨_,_,_,_,_,ok,⟨rfl,rfl⟩,first,(eq _ law 5 z tail).trans process,close⟩

theorem decode (eq : Same cap a b) (flag : UInt8) (tail : Bytes) (p : Policy)
    (s : Brotli.Standard) (k : Nat) :
    Extraction.decode p s k cap [openBytes flag a,tail] =
      Extraction.decode p s k cap [openBytes flag b,tail] :=
  frame _ (driver p s k) eq flag tail

theorem any_suffix (eq : Same full a b) (flag : UInt8) (tail : Bytes) (p : Policy)
    (s : Brotli.Standard) (k : Nat) :
    extract p s k (openBytes flag a++tail) = extract p s k (openBytes flag b++tail) := by
  have hit := congrArg (Option.map Prod.fst) (decode eq flag tail p s k)
  change Extraction.archive p s k _ = Extraction.archive p s k _ at hit
  rw [Extraction.exact,Extraction.exact] at hit
  simpa using hit

end RCompress.Container.Pad.Exchange
