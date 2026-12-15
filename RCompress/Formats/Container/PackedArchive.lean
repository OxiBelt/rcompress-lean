import RCompress.Formats.Container.PackedDispatch
import RCompress.Formats.Container.HeaderAdmission
import RCompress.Formats.Container.Roundtrip

namespace RCompress.Container.Stream.Packed
open Wire

inductive Packet where
  | header (remaining : Bytes)
  | active (current : State)

def compress : Fused.Packet → Packet
  | .header bs => .header bs
  | .active z => .active (save z)

def Legal : Fused.Packet → Prop
  | .header _ => True
  | .active z => Ready z

def Corresponds (x : Option Fused.Packet) (y : Option Packet) :=
  y = x.map compress ∧ ∀ z, x = some z → Legal z

variable (p : Policy) (s : Brotli.Standard) (k cap : Nat)

def base : Consumer Packet (Archive × Nat) where
  step q b := match q with
    | .header (h::rest) => if h = b then some (.header rest) else none
    | .header [] =>
      if b.toNat%4 = 0 then
        ((Extraction.driver p s k).beginFrame b).map (fun z => .active (.boundary (5,z)))
      else none
    | .active x => (step p s k cap x b).map .active
  close q := match q with
    | .header _ => none
    | .active x =>
      ((consumer p s k cap).close x).bind fun (i,t) => (Extraction.driver p s k).close i t

theorem move {q : Fused.Packet} (ok : Legal q) (b : UInt8) :
    Corresponds ((Fused.driver p s k cap).step q b) ((base p s k cap).step (compress q) b) := by
  cases q with
  | active x =>
    obtain ⟨eq,pres⟩ := transition p s k cap (z := x) ok b
    change Corresponds ((Fused.step p s k cap x b).map _) ((step p s k cap (save x) b).map _)
    rw [eq]
    cases h : Fused.step p s k cap x b with
    | none => exact ⟨rfl,by simp⟩
    | some z => exact ⟨rfl,fun _ e => by cases e;exact pres _ h⟩
  | header bs =>
    cases bs with
    | cons =>
      simp only [Fused.driver,base,compress]
      split
      · exact ⟨rfl,fun _ e => by cases e;trivial⟩
      · exact ⟨rfl,by simp⟩
    | nil =>
      simp only [Fused.driver,base,compress]
      split
      · cases (Extraction.driver p s k).beginFrame b with
        | none => exact ⟨rfl,by simp⟩
        | some => exact ⟨rfl,fun _ e => by cases e;trivial⟩
      · exact ⟨rfl,by simp⟩

theorem leave (q : Fused.Packet) :
    (base p s k cap).close (compress q) = (Fused.driver p s k cap).close q := by
  cases q with
  | header => rfl
  | active z =>
    cases z with
    | body i z m len a => cases len;rfl
    | _ => rfl

end RCompress.Container.Stream.Packed

namespace RCompress.Container.Stream.Packed
open Wire

def boundary (cap : Nat) : Packet → Bool
  | .active (.boundary (i,layout,_)) => Forecast.possibleAt cap i layout.pending
  | _ => true

def checking : Packet → Bool
  | .active (.body _ _ _ _ ⟨0,.special _⟩) => true
  | _ => false

theorem before (q : Fused.Packet) : checking (compress q) = Forecast.checking q := by
  cases q with
  | header => rfl
  | active z =>
    cases z with
    | body i c m len a =>
      cases len
      rcases a with ⟨(_|_),(_|_|_|_)⟩ <;> rfl
    | _ => rfl

theorem after (cap : Nat) (q : Fused.Packet) : boundary cap (compress q) = Forecast.boundary cap q := by
  cases q with
  | header => rfl
  | active z =>
    cases z with
    | body i c m len a => cases len;rfl
    | boundary u => rcases u with ⟨_,_,_⟩;rfl
    | _ => rfl

variable (guarded : Bool) (p : Policy) (s : Brotli.Standard) (k cap : Nat)

def driver : Consumer Packet (Archive × Nat) :=
  let d := base p s k cap
  if guarded then
    {d with step := fun q b =>
      (d.step q b).bind fun t =>
        if checking q then (if boundary cap t then some t else none) else some t}
  else d

def standard := if guarded then Forecast.driver p s k cap else Fused.driver p s k cap

theorem step_eq {q : Fused.Packet} (ok : Legal q) (b : UInt8) :
    Corresponds ((standard guarded p s k cap).step q b)
      ((driver guarded p s k cap).step (compress q) b) := by
  cases guarded with
  | false => exact move p s k cap ok b
  | true =>
    obtain ⟨eq,pres⟩ := move p s k cap ok b
    simp only [standard,driver,Forecast.driver,↓reduceIte,eq,before]
    cases h : (Fused.driver p s k cap).step q b with
    | none => exact ⟨rfl,by simp⟩
    | some z =>
      simp only [Option.map_some,Option.bind_some,after]
      split
      · split
        · exact ⟨rfl,fun _ e => by cases e;exact pres _ h⟩
        · exact ⟨rfl,by simp⟩
      · exact ⟨rfl,fun _ e => by cases e;exact pres _ h⟩

end RCompress.Container.Stream.Packed

namespace RCompress.Container.Stream.Packed
open Wire

variable (guarded : Bool) (p : Policy) (s : Brotli.Standard) (k cap : Nat)

theorem feed {q : Fused.Packet} (ok : Legal q) (xs : Bytes) :
    Corresponds ((standard guarded p s k cap).offer q xs)
      ((driver guarded p s k cap).offer (compress q) xs) := by
  induction xs generalizing q with
  | nil => exact ⟨rfl,fun _ h => by cases h;exact ok⟩
  | cons b bs ih =>
    have ⟨eq,pres⟩ := step_eq guarded p s k cap ok b
    rw [Consumer.offer,List.foldlM_cons,Consumer.offer,List.foldlM_cons,eq]
    cases h : (standard guarded p s k cap).step q b with
    | none => exact ⟨rfl,by simp⟩
    | some z => exact ih (pres _ h)

theorem packets {q : Fused.Packet} (ok : Legal q) (xs : Bytes) :
    (driver guarded p s k cap).finish (compress q) xs =
      (standard guarded p s k cap).finish q xs := by
  rw [Consumer.finish,Consumer.finish,(feed guarded p s k cap ok xs).1]
  cases (standard guarded p s k cap).offer q xs with
  | none => rfl
  | some t => cases guarded <;> exact leave p s k cap t

def decode (parts : List Bytes) :=
  (driver guarded p s k cap).endPackets (.header Frame.signature) parts

theorem equivalent (parts : List Bytes) :
    decode guarded p s k cap parts = Extraction.decode p s k cap parts := by
  rw [decode,Consumer.regroup,← show compress (.header Frame.signature) = .header Frame.signature
    from rfl,packets _ _ _ _ _ (by trivial)]
  cases guarded with
  | false =>
    rw [← Fused.exact,Fused.decode,Consumer.regroup]
    rfl
  | true =>
    rw [← Forecast.equivalent,Forecast.decode,Consumer.regroup]
    rfl

theorem accepted {parts : List Bytes} {a : Archive} {j : Nat} :
    decode guarded p s k cap parts = some (a,j) ↔
      ∃ f t, Structure p.profile f parts.flatten ∧ Admitted cap f.chunks ∧
        Run p s {} k f.entries t j ∧ t.Final ∧ t.exported = a := by
  rw [equivalent,Extraction.accepted]

theorem all (parts : List Bytes) :
    (decode guarded p s k full parts).map Prod.fst = extract p s k parts.flatten := by
  rw [equivalent]
  exact Extraction.exact ..

end RCompress.Container.Stream.Packed

namespace RCompress.Container.Stream.Packed

variable (guarded : Bool) (p : Policy) (s : Brotli.Standard) {k : Nat}
    {xs wire : Bytes} {parts : List Bytes}

theorem compact (fit : xs.length + 3 < 2^63) (credit : xs.length ≤ k)
    (chunks : parts.flatten = Store.compact p.profile xs) :
    (decode guarded p s k full parts).map Prod.fst = some (Store.archive xs) := by
  rw [all,chunks,Store.compact_roundtrip p s fit credit]

theorem complete (fit : xs.length + 54 < 2^63) (credit : xs.length ≤ k)
    (chunks : parts.flatten = Store.complete p.profile xs) :
    (decode guarded p s k full parts).map Prod.fst = some (Store.archive xs) := by
  rw [all,chunks,Store.complete_roundtrip p s fit credit]

theorem compressed (stream : Brotli.Stream s.context (Brotli.ordinary s) false wire xs)
    (fit : (Store.plain (.br xs.length) wire).put.length < 2^63) (len : xs.length < 2^63)
    (credit : xs.length ≤ k) (chunks : parts.flatten = Store.wrap p.profile (.br xs.length) wire) :
    (decode guarded p s k full parts).map Prod.fst = some (Store.archive xs) := by
  rw [all,chunks,Store.br_roundtrip p s stream fit len credit]

end RCompress.Container.Stream.Packed
