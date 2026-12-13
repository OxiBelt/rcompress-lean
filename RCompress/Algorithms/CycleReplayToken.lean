import RCompress.Pipeline.GuardRefresh

namespace RCompress.LZ.Rotate
open Brotli.Rolling

def step (p : Limits) (s : Ring) : Token → Option (Buffer × Ring)
  | .lit x => some (#[x],s.bulk p.window #[x])
  | .copy d n =>
    if Range p d n ∧ 0 < d ∧ d ≤ s.used then
      let out := (freeze s #[] d).pull 0 n
      some (out,immediate s #[] p.window d out)
    else none

def journey (p : Limits) (s : Ring) (acc : Buffer) : List Token → Option (Buffer × Ring)
  | [] => some (acc,s)
  | t::ts => do
    let (out,next) ← step p s t
    journey p next (acc++out) ts

def replay (p : Limits) (h : Bytes) (ts : List Token) :=
  journey p (Ring.wrap (retain p.window h).toArray) #[] ts

variable {p : Limits} {s : Ring} {h : Bytes} {t : Token} {d n : Nat}

theorem frozen_eq (state : s.Growing p.window h) (valid : d ≤ p.window)
    (pos : 0 < d) (ready : d ≤ h.length) (n : Nat) :
    ((freeze s #[] d).pull 0 n).toList = scalar h d n := by
  rw [Snapshot.result,frozen state pos (by simp;omega)]
  simp only [fullView,List.nil_append]
  have ok := (copy_retain (h := h) valid).mp
    (periodic_spec (n := n) pos (by rw [retain_length];omega))
  rw [ok.unique,periodic_length]

theorem enough (state : s.Growing p.window h) (range : Range p d n) :
    d ≤ s.used ↔ d ≤ h.length := by
  have := state.1.used
  have := range.1;omega

theorem semantic (state : s.Growing p.window h) :
    (step p s t).map (fun z => z.1.toList) = step? p h t := by
  cases t with
  | lit => rfl
  | copy d n =>
    by_cases valid : Range p d n
    · by_cases pos : 0 < d ∧ d ≤ h.length
      · simp [step,step?,valid,enough state valid,pos.1,pos.2,frozen_eq state valid.1 pos.1 pos.2]
      · simp [step,step?,valid,enough state valid,pos]
    · simp [step,step?,valid]

theorem maintained (state : s.Growing p.window h) {out : Buffer} {z : Ring}
    (hit : step p s t = some (out,z)) : z.Growing p.window (h++out.toList) := by
  cases t with
  | lit x =>
    cases hit
    exact state.bulk _
  | copy d n =>
    rw [step] at hit
    split at hit
    next yes =>
      cases hit
      obtain ⟨valid,pos,le⟩ := yes
      have window := valid.1
      have bound := (enough state valid).mp le
      exact immediate_ok state (by omega) pos (by simp;omega) (Snapshot.result _ _ n)
    next => contradiction

theorem journey_eq (state : s.Growing p.window h) (acc : Buffer) (ts : List Token) :
    (journey p s acc ts).map (fun z => z.1.toList) =
      (decode p h ts).map (acc.toList ++ ·) := by
  induction ts generalizing h s acc with
  | nil => simp [journey,decode]
  | cons t ts ih =>
    rw [journey,decode,← semantic (t := t) state]
    cases hit : step p s t with
    | none => rfl
    | some pair =>
      obtain ⟨out,next⟩ := pair
      simp [ih (maintained state hit),List.append_assoc]
      cases decode p (h++out.toList) ts <;> rfl

theorem exact_replay (p : Limits) (h : Bytes) (ts : List Token) :
    (replay p h ts).map (fun z => z.1.toList) = decode p h ts := by
  have state : (Ring.wrap (retain p.window h).toArray).Growing p.window h := Ring.packed (by simp)
  rw [replay,journey_eq state]
  cases decode p h ts <;> rfl

theorem capped (state : s.Growing p.window h) {acc out : Buffer} {ts : List Token} {z : Ring}
    (found : journey p s acc ts = some (out,z)) :
    ∃ added, out.toList = acc.toList ++ added ∧ z.Growing p.window (h++added) := by
  induction ts generalizing h s acc with
  | nil =>
    cases found
    exact ⟨[],by simp,by simpa⟩
  | cons t ts ih =>
    rw [journey] at found
    obtain ⟨⟨chunk,next⟩,hit,ready⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨rest,eq,valid⟩ := ih (maintained state hit) ready
    exact ⟨chunk.toList++rest,by simpa [List.append_assoc] using eq,
      by rwa [← List.append_assoc]⟩

theorem final_ring {ts : List Token} {out : Buffer} {z : Ring}
    (found : replay p h ts = some (out,z)) :
    Expands p h ts out.toList ∧ z.Growing p.window (h++out.toList) := by
  have state : (Ring.wrap (retain p.window h).toArray).Growing p.window h := Ring.packed (by simp)
  obtain ⟨_,eq,valid⟩ := capped state found
  have ok := exact_replay p h ts
  rw [found,Option.map_some] at ok
  simp at eq
  exact ⟨decode_iff.mp ok.symm,eq.symm ▸ valid⟩

end RCompress.LZ.Rotate
