import RCompress.Algorithms.Waves.SpanCost
import RCompress.Algorithms.Waves.ParserReplay

namespace RCompress.LZ.Wave.Joint.Selector

variable {σ τ : Type} {g : Tariff σ τ} {a : Graph} {w cap i : Nat}
    (sel : Selector g a w cap) {read : Lookup σ τ}

def expand (i : Nat) (read : Lookup σ τ) :=
  (sel.edges i).flatMap (proposals g w cap i read)

variable [DecidableEq σ]

def Ready (i : Nat) (read : Lookup σ τ) :=
  ∀ t ∈ sel.edges i, (Row.order σ τ).Frontier
    (Viable g a w cap (i+t.size)) (read (i+t.size))

def step (i : Nat) (read : Lookup σ τ) :=
  if i < a.input.size then (Row.order σ τ).prune (sel.expand i read) else [Row.empty g]

theorem valid (ready : sel.Ready i read) {x : Row σ τ} (hit : x ∈ sel.expand i read) :
    Viable g a w cap i x := by
  obtain ⟨t,seen,mem⟩ := List.mem_flatMap.mp hit
  obtain ⟨fits,y,inside,o,yes,rfl⟩ := proposal.mp mem
  exact Joint.next (sel.allowed i t seen).1 fits ((ready t seen).valid y inside) yes

theorem step_ok (wide : 0 < w) (ready : sel.Ready i read) :
    (Row.order σ τ).Frontier (Viable g a w cap i) (sel.step i read) := by
  rw [step]
  split
  next live =>
    apply Preference.prune_ok
    · exact fun _ hit => sel.valid ready hit
    intro x ok
    obtain ⟨t,edge,fit,y,prior,o,offer,rfl⟩ := unfoldRow live ok
    obtain ⟨u,hit,rep⟩ := sel.covers i t edge fit
    obtain ⟨legal,room⟩ := sel.allowed i u hit
    have right := ready u hit
    rw [rep.size] at right
    obtain ⟨z,mem,le⟩ := right.covers y prior
    have good := prior.good wide
    obtain ⟨r,existsOffer,first⟩ := rep.extend good offer
    obtain ⟨yes,second⟩ := Row.earlier (x := z) (y := y) le
      ((right.valid _ mem).good wide) good legal.1 cap existsOffer
    refine ⟨Row.prepend w cap u z r,?_,(Row.order σ τ).trans second first⟩
    exact List.mem_flatMap.mpr ⟨u,hit,proposal.mpr
      ⟨room,z,by rwa [rep.size],r,yes,rfl⟩⟩
  next stop => exact finalRow (Nat.le_of_not_gt stop)

end RCompress.LZ.Wave.Joint.Selector

namespace RCompress.LZ.Wave.Joint.Selector

variable {σ τ : Type} [DecidableEq σ] {g : Tariff σ τ} {a : Graph} {w cap : Nat}
    (sel : Selector g a w cap)

def compute (i : Nat) (q : Ring.Store σ τ) :=
  sel.step i (fun j => q.read [] (j-i))

def build (slots : Nat) : Nat → Ring.Store σ τ
  | 0 => Local.Recent.init slots []
  | d+1 =>
    let old := build slots d
    old.push (sel.compute (a.input.size-d) old)

def row (slots d : Nat) := sel.compute (a.input.size-d) (sel.build slots d)

def meaning (slots k : Nat) := sel.row slots (k-1)

theorem history (slots d : Nat) :
    (sel.build slots d).Holds slots d (sel.meaning slots) := by
  induction d with
  | zero => exact Local.Recent.empty ..
  | succ d ih => exact Local.Recent.append ih

theorem held {d slots i : Nat} (whereAt : i = a.input.size-d)
    (fit : d ≤ a.input.size) {t : Token} (hit : t ∈ sel.edges i) (small : t.size ≤ slots) :
    (sel.build slots d).read [] (i+t.size-i) = sel.row slots (a.input.size-(i+t.size)) := by
  have move := (sel.allowed i t hit).1.1.move
  have eq := (sel.history slots d).fetch t.size move.1 small (by omega) []
  rw [Nat.add_sub_cancel_left,eq,meaning,show d+1-t.size-1 = a.input.size-(i+t.size) by omega]

end RCompress.LZ.Wave.Joint.Selector

namespace RCompress.LZ.Wave.Joint.Selector

variable {σ τ : Type} [DecidableEq σ] {g : Tariff σ τ} {a : Graph} {w cap : Nat}
    (sel : Selector g a w cap) {slots start d : Nat}

theorem rows (wide : 0 < w) (room : Ring.Enough a start slots)
    (fit : d ≤ a.input.size-start) (valid : start ≤ a.input.size) :
    (Row.order σ τ).Frontier (Viable g a w cap (a.input.size-d)) (sel.row slots d) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    let i := a.input.size-d
    apply sel.step_ok wide
    intro t hit
    have move := (sel.allowed _ _ hit).1.1.move
    have bound := room i (by omega) t (Graph.edges_iff.mpr (sel.allowed _ _ hit).1)
    let j := i+t.size
    have prior := ih (a.input.size-j) (by omega) (by omega)
    rw [Nat.sub_sub_self (by omega : j ≤ a.input.size)] at prior
    change (Row.order σ τ).Frontier (Viable g a w cap j) ((sel.build slots d).read [] (i+t.size-i))
    rw [sel.held (i := i) rfl (by omega) hit bound]
    exact prior

def search (slots start : Nat) :=
  finish g (sel.row slots (a.input.size-start))

theorem answer (wide : 0 < w) (room : Ring.Enough a start slots)
    (valid : start ≤ a.input.size) : Answer g (a.Route start) w cap (sel.search slots start) := by
  have ok := sel.rows wide room (Nat.le_refl _) valid
  rw [Nat.sub_sub_self valid] at ok
  exact recover (sound a start) wide ok

theorem prices (wide : 0 < w) (room : Ring.Enough a start slots)
    (valid : start ≤ a.input.size) (x : Price) :
    x ∈ (sel.search slots start).map Solution.price ↔
    x ∈ (Joint.search g a w cap start).map Solution.price :=
  (sel.answer wide room valid).exact.trans (Joint.optimal wide).symm

end RCompress.LZ.Wave.Joint.Selector

namespace RCompress.LZ.Wave.Joint.Work

variable {σ τ : Type} [DecidableEq σ] (j : Work) (g : Tariff σ τ)
    (sel : Selector g j.restricted j.width j.cap)

def usingSelector :=
  sel.search (min (span j.restricted) j.source.length) j.history.length

theorem selected (wide : 0 < j.width) :
    Answer g j.routes j.width j.cap (j.usingSelector g sel) := by
  have valid : j.history.length ≤ j.restricted.input.size := by
    simp [restricted,HistoryGraph.clip,Graph.indexed,input]
  have slots := Ring.defaultSlots j.restricted j.history.length
  rw [j.remaining] at slots
  apply (sel.answer wide slots valid).change
  intro ts room
  exact HistoryGraph.route.trans (and_iff_left room)

theorem equal_prices (wide : 0 < j.width) (x : Price) :
    x ∈ (j.usingSelector g sel).map Solution.price ↔
    x ∈ (j.solve g).map Solution.price :=
  (j.selected g sel wide).exact.trans (j.valid g wide).exact.symm

theorem delivered_with (wide : 0 < j.width) {x : Solution σ τ}
    (hit : x ∈ j.usingSelector g sel) {α : Type} (send : α → UInt8 → α) (s : α) :
    x.replay send j.width j.cap j.history s = some (j.source.foldl send s) := by
  have ok := (j.selected g sel wide).valid x hit
  exact x.output send s ok (j.sound _ ok.1)

end RCompress.LZ.Wave.Joint.Work
