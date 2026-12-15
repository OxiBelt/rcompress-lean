import RCompress.Algorithms.Waves.DirectPolicy
import RCompress.Algorithms.Waves.BandExecution

namespace RCompress.LZ.Wave.Direct.Period
open Rebase

def witness (ts : List Token) (w c : Nat) :=
  (finalize w (Shortcut.Bands.feed (record w) c (initial w) ts)).reverse

def choose (ts : List Token) (w budget allowed : Nat) : Option Policy.Choice := do
  let c ← (query ts w budget allowed).1
  return ⟨c,cost w c ts,witness ts w c⟩

variable {p : Limits} {h out : Bytes} {ts : List Token} {w c b allowed : Nat}

theorem witness_eq (ts : List Token) (w c : Nat) :
    witness ts w c = plan w (Shortcut.program c ts) := by
  rw [witness,Shortcut.Bands.fused];rfl

theorem certified (valid : Expands p h ts out) (wide : 0 < w)
    (best : Policy.Minimum ts [mode w] (fun _ => 1) b allowed c) :
    Policy.Certified ts [mode w] (fun _ => 1) b allowed
      ⟨c,cost w c ts,witness ts w c⟩ := by
  have ⟨le,ok,low⟩ := best
  have ⟨room,limit⟩ := (decision valid wide).mp ok
  have live := Shortcut.accurate c valid
  have prog := maximal valid room
  have mem := Bounds.adjust prog (Nat.le_trans prog.bounded le)
  have ⟨legal,len,_⟩ := optimal (Direct.live live wide)
  rw [← witness_eq] at legal len
  rw [← result valid wide] at len
  have price := (Uniform.unit _).trans len
  have minimal : ∀ ys, Program allowed ts ys → ∀ us, Schedule [mode w] ys us →
      bill (fun _ => 1) us ≤ b → c ≤ demand ys := by
    intro ys possible us yes under
    exact low _ possible.bounded
      ⟨ys,Bounds.adjust possible (Nat.le_refl _),us,yes,under⟩
  have actual := Nat.le_antisymm prog.bounded (minimal _ mem _ legal (by rw [price];exact limit))
  refine ⟨mem,actual,le,legal,price,limit,minimal,?_⟩
  intro ys chosen fits us yes
  rw [Uniform.unit]
  exact cheapest valid wide (Bounds.adjust chosen fits) yes

theorem certificate (valid : Expands p h ts out) (wide : 0 < w) (b allowed : Nat) :
    match choose ts w b allowed with
    | none => ¬ Within ts [mode w] (fun _ => 1) b allowed
    | some q => Policy.Certified ts [mode w] (fun _ => 1) b allowed q := by
  have h := answer valid wide b allowed
  cases found : (query ts w b allowed).1 with
  | none => rw [found] at h;rw [choose,found];exact h
  | some c =>
    rw [found] at h
    rw [choose,found]
    exact certified valid wide h

end RCompress.LZ.Wave.Direct.Period

namespace RCompress.LZ.Wave.Direct.Period
open Rebase

def consume {α : Type} (emit : α → UInt8 → α) (p : Limits) (h : Bytes)
    (credit : Nat) (ts : List Token) (w budget allowed : Nat) (s : α) : Option α := do
  guard (check p h.length credit ts && decide (0 < w))
  let q ← choose ts w budget (min p.window allowed)
  Rebase.Buffer.finish (Rebase.Buffer.run emit [mode w] h ts q s)

variable {α : Type} (emit : α → UInt8 → α) {p : Limits} {h out : Bytes}
    {ts : List Token} {w b allowed credit : Nat}

theorem delivered {q : Policy.Choice} (s : α) (valid : Expands p h ts out)
    (ok : Policy.Certified ts [mode w] (fun _ => 1) b allowed q) :
    Rebase.Buffer.finish (Rebase.Buffer.run emit [mode w] h ts q s) = some (out.foldl emit s) := by
  have live := ok.spec.read valid
  have eq := Rebase.Buffer.complete emit s ok.schedule (Nat.le_of_eq ok.exact) live
  rw [Policy.Choice.ops] at eq
  rw [Rebase.Buffer.run,Shortcut.Bands.fused,eq]
  rfl

theorem accept (s v : α) :
    consume emit p h credit ts w b allowed s = some v ↔
    0 < w ∧ ∃ out, Expands p h ts out ∧ out.length ≤ credit ∧
      Within ts [mode w] (fun _ => 1) b (min p.window allowed) ∧ out.foldl emit s = v := by
  rw [consume]
  cases test : (check p h.length credit ts && decide (0 < w)) with
  | false =>
    refine iff_of_false (by intro no;contradiction) ?_
    rintro ⟨wide,_,valid,fit,_⟩
    rw [Wave.enough valid fit,decide_eq_true wide] at test
    contradiction
  | true =>
    obtain ⟨ready,wide⟩ := Bool.and_eq_true_iff.mp test
    have positive := of_decide_eq_true wide
    change (choose ts w b (min p.window allowed)).bind _ = some v ↔ _
    constructor
    · intro hit
      obtain ⟨q,chosen,done⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨u,live,fit⟩ := Wave.complete ready
      have ok := certificate live positive b (min p.window allowed)
      rw [chosen] at ok
      change Policy.Certified _ _ _ _ _ _ at ok
      exact ⟨positive,u,live,fit,ok.possible,Option.some.inj ((delivered emit s live ok).symm.trans done)⟩
    · rintro ⟨_,u,valid,fit,yes,rfl⟩
      have ok := certificate valid positive b (min p.window allowed)
      cases found : choose ts w b (min p.window allowed) with
      | none =>
        rw [found] at ok
        exact (ok yes).elim
      | some q =>
        rw [found] at ok
        exact delivered emit s valid ok

end RCompress.LZ.Wave.Direct.Period
