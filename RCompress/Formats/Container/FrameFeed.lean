import RCompress.Formats.Container.ChunkFold

namespace RCompress.Container.Stream
open Wire

structure Sink (τ α : Type) where
  beginFrame : UInt8 → Option τ
  push : Handler τ
  close : Nat → τ → Option α

inductive Stage (cap : Nat) (τ : Type) where
  | header (remaining : Bytes)
  | words (d : Delivery cap τ)

namespace Sink
variable {τ α : Type}

def consumer (p : Sink τ α) (cap : Nat) : Consumer (Stage cap τ) α where
  step z b := match z with
    | .header (h::t) => if h = b then some (.header t) else none
    | .header [] =>
      if b.toNat%4 = 0 then
        (p.beginFrame b).map (fun s => .words (.boundary (5,s)))
      else none
    | .words d => ((delivery cap p.push).step d b).map Stage.words
  close z := match z with
    | .header _ => none
    | .words d => ((delivery cap p.push).close d).bind fun (i,v) => p.close i v

def packets (p : Sink τ α) (cap : Nat) (parts : List Bytes) :=
  (p.consumer cap).endPackets (.header Frame.signature) parts

/-- Whole-frame post-processing. It receives a parsed frame and
    uses the separate batch offset construction. -/
def process (p : Sink τ α) (f : Frame) : Option α := do
  let s ← p.beginFrame f.flags
  let t ← f.entries.foldlM p.push s
  p.close f.size t

def allowed (cap : Nat) (f : Frame) : Bool :=
  f.chunks.all (fun c => c.payloadSize ≤ cap)

end Sink
end RCompress.Container.Stream

namespace RCompress.Container.Stream.Sink
open Wire

variable {τ α : Type} {cap : Nat} {p : Sink τ α} {xs : Bytes} {y : α}

theorem words (p : Sink τ α) (cap : Nat) (d : Delivery cap τ) (xs : Bytes) :
    (p.consumer cap).finish (.words d) xs =
      ((delivery cap p.push).finish d xs).bind fun (i,t) => p.close i t := by
  induction xs generalizing d with
  | nil => rfl
  | cons b bs ih =>
    rw [Consumer.first,Consumer.first]
    change (((delivery cap p.push).step d b).map Stage.words).bind _ = _
    cases e : (delivery cap p.push).step d b with
    | none => rfl
    | some u => exact ih u

theorem head_iff (a : Bytes) :
    (p.consumer cap).finish (.header a) xs = some y ↔
      ∃ b : UInt8, ∃ rest s i t, b.toNat%4 = 0 ∧ xs = a++(b::rest) ∧ p.beginFrame b = some s ∧
        send cap p.push 5 s rest = some (i,t) ∧ p.close i t = some y := by
  induction a generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [Consumer.finish,Consumer.offer,consumer]
    | cons b rest =>
      rw [Consumer.first]
      change ((if b.toNat%4 = 0 then (p.beginFrame b).map
        (fun s => Stage.words (.boundary (5,s))) else none).bind _) = _ ↔ _
      constructor
      · intro hit
        split at hit
        next yes =>
          obtain ⟨z,h,ok⟩ := Option.bind_eq_some_iff.mp hit
          obtain ⟨s,start,rfl⟩ := Option.map_eq_some_iff.mp h
          rw [words] at ok
          obtain ⟨⟨i,t⟩,last,done⟩ := Option.bind_eq_some_iff.mp ok
          exact ⟨b,rest,s,i,t,yes,rfl,start,last,done⟩
        next => contradiction
      · rintro ⟨v,r,s,i,t,yes,eq,start,last,done⟩
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        rw [ite_eq_left yes,start,Option.map_some,Option.bind_some,words]
        exact Option.bind_eq_some_iff.mpr ⟨(i,t),last,done⟩
  | cons h a ih =>
    cases xs with
    | nil => simp [Consumer.finish,Consumer.offer,consumer]
    | cons b rest =>
      rw [Consumer.first]
      change ((if h = b then some (Stage.header a) else none).bind _) = _ ↔ _
      by_cases same : h = b
      · subst b;simp [ih]
      · simp [same,Ne.symm same]

end RCompress.Container.Stream.Sink

namespace RCompress.Container.Stream.Sink
open Wire

variable {τ α : Type} {cap : Nat} {p : Sink τ α} {f : Frame}
  {parts : List Bytes} {y : α}

theorem permitted : allowed cap f ↔ Admitted cap f.chunks := by
  simp [allowed,List.all_eq_true,Admitted]

theorem process_iff : p.process f = some y ↔
    ∃ s t, p.beginFrame f.flags = some s ∧ (locate 5 f.chunks).foldlM p.push s = some t ∧
      p.close f.size t = some y := by
  simp [process,Frame.entries,offsets_eq,Option.bind_eq_some_iff]

theorem packets_iff : p.packets cap parts = some y ↔
    ∃ f, Frame.WireWord f parts.flatten ∧ Admitted cap f.chunks ∧ p.process f = some y := by
  rw [packets,Consumer.regroup,head_iff]
  constructor
  · rintro ⟨b,r,s,i,t,yes,eq,go,sent,finish⟩
    obtain ⟨rfl,cs,raw,ok,pushed⟩ := send_iff.mp sent
    have size : (Frame.mk b cs).size = 5+r.length := by
      simp only [Frame.size,endOffset,actual_size raw]
    exact ⟨⟨b,cs⟩,⟨yes,r,raw,eq⟩,ok,process_iff.mpr
      ⟨s,t,go,pushed,by rw [size];exact finish⟩⟩
  · rintro ⟨f,⟨yes,r,raw,eq⟩,ok,done⟩
    obtain ⟨s,t,go,pushed,finish⟩ := process_iff.mp done
    have size : f.size = 5+r.length := by rw [Frame.size,endOffset,actual_size raw]
    exact ⟨_,r,s,f.size,t,yes,eq,go,send_iff.mpr ⟨size,_,raw,ok,pushed⟩,finish⟩

theorem packet_eq (p : Sink τ α) (cap : Nat) (parts : List Bytes) :
    p.packets cap parts = (Frame.parse parts.flatten).bind fun f =>
      if allowed cap f then p.process f else none := by
  apply Option.ext
  intro y
  rw [packets_iff,Option.bind_eq_some_iff]
  apply exists_congr
  intro f
  rw [Frame.parse_iff]
  by_cases h : allowed cap f <;> simp [h,← permitted]

theorem run (p : Sink τ α) (parts : List Bytes) :
    p.packets full parts = (Frame.parse parts.flatten).bind p.process := by
  apply Option.ext
  intro y
  rw [packets_iff,Option.bind_eq_some_iff]
  apply exists_congr
  intro f
  rw [Frame.parse_iff]
  apply and_congr_right
  rintro ⟨_,_,seq,_⟩
  exact and_iff_right (unrestricted seq)

end RCompress.Container.Stream.Sink

namespace RCompress.Container.Stream

/-- A collecting sink for semantic comparison. Other sinks can consume
    a single chunk without retaining a list of every preceding chunk. -/
def collect : Sink (UInt8 × List Chunk) Frame where
  beginFrame b := some (b,[])
  push s item := some (s.1,item.chunk::s.2)
  close _ s := some ⟨s.1,s.2.reverse⟩

def parse (parts : List Bytes) : Option Frame := collect.packets full parts

end RCompress.Container.Stream

namespace RCompress.Container.Stream

theorem push_all (cs rev : List Chunk) (b : UInt8) (i : Nat) :
    (locate i cs).foldlM collect.push (b,rev) = some (b,cs.reverse++rev) := by
  induction cs generalizing i rev with
  | nil => rfl
  | cons c cs ih =>
    rw [locate,List.foldlM_cons]
    change (locate (i+c.size) cs).foldlM collect.push (b,c::rev) = _
    rw [ih]
    simp [List.append_assoc]

theorem collect_eq (f : Frame) : collect.process f = some f := by
  rw [Sink.process,Frame.entries,offsets_eq]
  change (((locate 5 f.chunks).foldlM collect.push (f.flags,[])).bind
    (fun t => collect.close f.size t)) = _
  rw [push_all,List.append_nil,Option.bind_some]
  simp [collect]

theorem parse_eq (parts : List Bytes) : parse parts = Frame.parse parts.flatten := by
  rw [parse,Sink.run]
  cases e : Frame.parse parts.flatten with
  | none => rfl
  | some f => exact collect_eq f

theorem roundtrip {b : UInt8} {pieces : List Piece} {parts : List Bytes}
    (version : b.toNat%4 = 0) (ok : ∀ v ∈ pieces, Chunk.Writable v)
    (given : parts.flatten = Frame.put b pieces) :
    parse parts = some ⟨b,pieces.map Chunk.make⟩ := by
  rw [parse_eq,given,Frame.roundtrip version ok]

end RCompress.Container.Stream

namespace RCompress.Container.Stream.FrameTest
open Experiments.Box

def variants : List (String × List Bytes) :=
  let sample := Frame.put 4 syntaxPieces
  [("versions",(List.range 256).map fun i => Frame.put (UInt8.ofNat i) [.padding 0]),
   ("signature",(List.range 4).map fun i => sample.set i 255),
   ("truncated",(List.range (sample.length+1)).map sample.take),
   ("multi",[[],Frame.signature,Frame.put 0 [],sample,redundant,short [],
     short [1,2,3],sample++[0],sample++[4,2],sample++[255]])]

def limited (limit : Nat) : Sink (Nat × Nat) (Nat × Nat) where
  beginFrame b := if b.toNat < 8 then some (0,0) else none
  push s item :=
    if s.1 < limit then some (s.1+1,s.2+item.offset) else none
  close i s := if s.1 = 0 then none else some (i,s.2)

def check (xs : Bytes) (parts : List Bytes) (cap limit : Nat) : Bool :=
  let p := limited limit
  let expected := Frame.parse xs
  let other := expected.bind fun f => if Sink.allowed cap f then p.process f else none
  parse parts == expected && p.packets cap parts == other

end RCompress.Container.Stream.FrameTest
