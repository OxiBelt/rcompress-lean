import RCompress.Formats.Container.RawPeak
import RCompress.Formats.Container.PlacementVector
import RCompress.Experiments.Container

namespace RCompress.Container.Stream.Pressure
open Wire Route

inductive Reader where
  | pocket
  | fixed
  | stream
  deriving BEq, DecidableEq, Repr

def Reader.pay : Reader → Chunk → Nat
  | .pocket => Buffered.delta true
  | .fixed => Buffered.delta false
  | .stream => extra

def bill (r : Reader) (p : Profile) (z : LayoutState) : List Located → Nat
  | [] => z.pending.volume
  | a::xs => max (z.pending.volume + r.pay a.chunk) (bill r p (z.step p a) xs)

theorem floor (r : Reader) (p : Profile) (z : LayoutState) (xs : List Located) :
    z.pending.volume ≤ bill r p z xs := by
  cases xs with
  | nil => exact Nat.le_refl _
  | cons => rw [bill];omega

structure Costed {σ : Type} (r : Reader) (p : Policy) (s : Brotli.Standard) (k cap : Nat)
    (d : Consumer σ Position) (charge : σ → Nat) (ready : Position → σ) : Prop where
  atRest : ∀ u, charge (ready u) = owed u
  exact : ∀ {u v c xs}, Chunk.Word c xs → c.payloadSize ≤ cap →
    advance (Extraction.driver p s k).push u c = some v →
    d.offer (ready u) xs = some (ready v) ∧
    Occupancy.peak d charge (ready u) xs = max (owed u + r.pay c) (owed v)

theorem packedModel (p : Policy) (s : Brotli.Standard) (k cap : Nat) :
    Costed .stream p s k cap (Packed.consumer p s k cap) packed .boundary :=
  ⟨fun _ => rfl,complete⟩

theorem oldModel (p : Policy) (s : Brotli.Standard) (k cap : Nat) (fullCost : Bool) :
    Costed (if fullCost then .pocket else .fixed) p s k cap (Buffered.reader p s k cap)
      (Buffered.live fullCost) .boundary := by
  cases fullCost <;> exact ⟨fun _ => rfl,Buffered.complete _⟩

end RCompress.Container.Stream.Pressure

namespace RCompress.Container.Stream.Pressure
open Wire Route

variable {σ : Type} {r : Reader} {p : Policy} {s : Brotli.Standard} {k cap : Nat}
    {d : Consumer σ Position} {charge : σ → Nat} {ready : Position → σ}
    {cs : List Chunk} {xs : Bytes} {u v : Position}

theorem effective {c : Chunk} (run : advance (Extraction.driver p s k).push u c = some v) :
    u.2.1.step p.profile ⟨u.1,c⟩ = v.2.1 ∧ v.1 = u.1+c.size := by
  have first := control run
  rw [LayoutState.attempt] at first
  obtain ⟨t,_,eq⟩ := Option.map_eq_some_iff.mp run
  split at first
  · contradiction
  · exact ⟨Option.some.inj first,by rw [← eq]⟩

theorem Costed.sequence (model : Costed r p s k cap d charge ready)
    (bytes : ByteGrammar.Sequence Chunk.parser cs xs) (safe : Admitted cap cs)
    (run : cs.foldlM (advance (Extraction.driver p s k).push) u = some v) :
    d.offer (ready u) xs = some (ready v) ∧
    Occupancy.peak d charge (ready u) xs = bill r p.profile u.2.1 (locate u.1 cs) := by
  induction bytes generalizing u with
  | nil =>
    cases run
    exact ⟨rfl,model.atRest _⟩
  | @cons c head cs rest word seq ih =>
    obtain ⟨fit,more⟩ := List.forall_mem_cons.mp safe
    rw [List.foldlM_cons] at run
    obtain ⟨t,first,later⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨sent,cost⟩ := model.exact (Chunk.parser_iff.mp word) fit first
    obtain ⟨next,tail⟩ := ih more later
    obtain ⟨eq,pos⟩ := effective first
    rw [Consumer.append,sent,Option.bind_some,Occupancy.append _ _ sent,cost,tail,
      locate,bill,eq,← pos,Nat.max_assoc,owed,owed,Nat.max_eq_right (floor _ _ _ _)]
    exact ⟨next,rfl⟩

theorem Costed.located (model : Costed r p s k cap d charge ready)
    (bytes : ByteGrammar.Sequence Chunk.parser cs xs) (safe : Admitted cap cs)
    {i : Nat} {z t : MachineState}
    (run : (locate i cs).foldlM (Extraction.driver p s k).push z = some t) :
    Occupancy.peak d charge (ready (i,z)) xs = bill r p.profile z.1 (locate i cs) :=
  (model.sequence (u := (i,z)) (v := (endOffset i cs,t)) bytes safe
    (by rw [locate_fold,run];rfl)).2

end RCompress.Container.Stream.Pressure

namespace RCompress.Wire.Occupancy

variable {σ τ α β : Type}

theorem embedding (a : Consumer σ α) (b : Consumer τ β) (x : σ → Nat) (y : τ → Nat)
    (f : σ → τ) (same : ∀ z, y (f z) = x z)
    (step : ∀ z c, b.step (f z) c = (a.step z c).map f) (z : σ) (xs : Bytes) :
    peak b y (f z) xs = peak a x z xs := by
  induction xs generalizing z with
  | nil => exact same z
  | cons c cs ih =>
    rw [peak,peak,step,same]
    cases a.step z c with
    | none => rfl
    | some t => exact congrArg (max (x z)) (ih t)

theorem signature (d : Consumer σ α) (cost : σ → Nat) (head : Bytes → σ)
    (free : ∀ bs, cost (head bs) = 0) (sent : ∀ c bs, d.step (head (c::bs)) c = some (head bs))
    {flag : UInt8} {dest : σ} (endAt : d.step (head []) flag = some dest)
    (pre rest : Bytes) :
    peak d cost (head pre) (pre++flag::rest) = peak d cost dest rest := by
  induction pre with
  | nil =>
    rw [List.nil_append,peak,free,endAt]
    exact Nat.zero_max _
  | cons b bs ih =>
    rw [List.cons_append,peak,free,sent]
    exact (Nat.zero_max _).trans ih

end RCompress.Wire.Occupancy

namespace RCompress.Container.Stream.Pressure
open Wire Route

def begin (p : Policy) (k : Nat) (b : UInt8) : MachineState :=
  (LayoutState.start p.profile b,{},k)

def frameBill (r : Reader) (p : Profile) (f : Frame) :=
  bill r p (LayoutState.start p f.flags) f.entries

def recorded (count : Bool) {cap : Nat} : Extraction.Checkpoint cap → Nat
  | .header _ => 0
  | .words z => Buffered.live count z

def charged (count : Bool) (p : Policy) (s : Brotli.Standard) (k cap : Nat) (xs : Bytes) :=
  Occupancy.peak ((Extraction.driver p s k).consumer cap) (recorded count) (.header Frame.signature) xs

theorem equal (p : Policy) (s : Brotli.Standard) (k cap : Nat) (xs : Bytes) :
    charged true p s k cap xs = old p s k cap xs := by
  have eq : recorded true (cap := cap) = raw := by
    funext z
    cases z with
    | header => rfl
    | words u => exact Buffered.agrees u
  rw [charged,eq];rfl

theorem unpack (p : Policy) (s : Brotli.Standard) (k cap : Nat) {b : UInt8} (ok : b.toNat%4 = 0)
    (xs : Bytes) :
    cost p s k cap (Frame.signature++b::xs) =
    Occupancy.peak (Packed.consumer p s k cap) packed (.boundary (5,begin p k b)) xs := by
  let d := Packed.driver false p s k cap
  have first (c : UInt8) (bs : Bytes) :
      d.step (.header (c::bs)) c = some (.header bs) := ite_eq_left rfl
  have last : d.step (.header []) b = some (.active (.boundary (5,begin p k b))) := by
    change (if b.toNat%4 = 0 then _ else none) = _
    rw [ite_eq_left ok];rfl
  rw [cost,Occupancy.signature d _ Packed.Packet.header (fun _ => rfl) first last]
  exact Occupancy.embedding _ _ _ _ Packed.Packet.active (fun _ => rfl) (fun _ _ => rfl) _ _

theorem stored (count : Bool) (p : Policy) (s : Brotli.Standard) (k cap : Nat)
    {b : UInt8} (ok : b.toNat%4 = 0) (xs : Bytes) :
    charged count p s k cap (Frame.signature++b::xs) =
    Occupancy.peak (Buffered.reader p s k cap) (Buffered.live count) (.boundary (5,begin p k b)) xs := by
  let d := (Extraction.driver p s k).consumer cap
  have first (c : UInt8) (bs : Bytes) :
      d.step (.header (c::bs)) c = some (.header bs) := ite_eq_left rfl
  have last : d.step (.header []) b = some (.words (.boundary (5,begin p k b))) := by
    change (if b.toNat%4 = 0 then _ else none) = _
    rw [ite_eq_left ok];rfl
  rw [charged,Occupancy.signature d _ Stage.header (fun _ => rfl) first last]
  exact Occupancy.embedding _ _ _ _ Stage.words (fun _ => rfl) (fun _ _ => rfl) _ _

end RCompress.Container.Stream.Pressure

namespace RCompress.Container.Stream.Pressure
open Wire Route

def observed : Reader → Policy → Brotli.Standard → Nat → Nat → Bytes → Nat
  | .pocket => old
  | .fixed => charged false
  | .stream => cost

variable {p : Policy} {s : Brotli.Standard} {k cap : Nat} {f : Frame}
    {xs : Bytes} {parts : List Bytes} {out : Archive × Nat}

theorem realized (r : Reader) (wire : f.WireWord xs) (fit : Admitted cap f.chunks)
    (ok : (Extraction.driver p s k).process f = some out) :
    observed r p s k cap xs = frameBill r p.profile f := by
  obtain ⟨valid,bs,bytes,rfl⟩ := wire
  obtain ⟨q,t,h,run,_⟩ := Sink.process_iff.mp ok
  change some (begin p k f.flags) = some q at h
  cases h
  rw [frameBill,Frame.entries,offsets_eq]
  cases r with
  | pocket =>
    rw [observed,← equal,stored _ _ _ _ _ valid]
    exact (oldModel p s k cap true).located bytes fit run
  | fixed =>
    rw [observed,stored _ _ _ _ _ valid]
    exact (oldModel p s k cap false).located bytes fit run
  | stream =>
    rw [observed,unpack _ _ _ _ valid]
    exact (packedModel p s k cap).located bytes fit run

theorem all (ok : Extraction.decode p s k cap parts = some out) :
    ∃ f, Frame.parse parts.flatten = some f ∧ Admitted cap f.chunks ∧
      ∀ r, observed r p s k cap parts.flatten = frameBill r p.profile f := by
  obtain ⟨f,word,admit,done⟩ := Sink.packets_iff.mp ok
  exact ⟨_,Frame.parse_iff.mpr word,admit,fun r => realized r word admit done⟩

theorem budget (ok : Extraction.decode p s k cap parts = some out)
    (parse : Frame.parse parts.flatten = some f) (m : Nat) :
    Occupancy.Within (Packed.driver false p s k cap) packet (.header Frame.signature)
      parts.flatten m ↔ frameBill .stream p.profile f ≤ m := by
  obtain ⟨_,same,_,prices⟩ := all ok
  rw [parse] at same
  cases same
  rw [Occupancy.exact,← prices]
  rfl

end RCompress.Container.Stream.Pressure
