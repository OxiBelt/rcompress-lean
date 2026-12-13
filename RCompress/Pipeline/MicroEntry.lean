import RCompress.Pipeline.MicroRaw
import RCompress.Pipeline.MicroByte
import RCompress.Pipeline.MicroReference

namespace RCompress.Brotli.Micro
open Wire Rolling

def engage (k q : Nat) (u : State) (bs : Bits) :=
  let base := fun (_ : Unit) => existing q (Quota.event k q u bs)
  match u with
  | .body e b f c s (n+1) =>
    match (Brotli.command c s.commands).run bs with
    | none => base ()
    | some ((cmd,i),r) =>
      if 0 < cmd.insert ∧ cmd.insert ≤ n+1 then
        .move (.inner (begin e c f s (n+1) cmd i) b) r
      else base ()
  | .payload e b f (.raw n) => raw k q e b f n bs
  | _ => base ()

def step (k q : Nat) (u : Node) (bs : Bits) :=
  match u with
  | .outer s => engage k q s bs
  | .inner t b =>
    if t.remaining = 0 then afterInsert q t b bs else readOne q t b bs

variable {sent : Bytes} {k : Nat} {u : State} {s : Resume.Stage}

theorem outer (ok : Rel sent u s) (cap : s.demand ≤ k) (q : Nat) (bs : Bits) :
    Correct k q sent (Future k (.outer s) bs) (score k (.outer u) bs) (engage k q u bs) := by
  have fallback := existing_ok ok cap q bs
  cases ok with
  | @body _ e b h f c cats m valid =>
    cases m with
    | zero => exact fallback
    | succ n =>
      simp only [engage]
      cases got : (Brotli.command c cats.commands).run bs with
      | none => exact fallback
      | some pair =>
        obtain ⟨⟨cmd,i⟩,r⟩ := pair
        dsimp only
        split
        next yes =>
          have fit := yes.2
          have positive := yes.1
          have smaller := Grammar.consumed got
          change h.bytes.size+(n+1) ≤ k at cap
          refine ⟨⟨.inner (begin e c f cats (n+1) cmd i) h, .inner valid ?_,
            funext fun _ => tag positive fit got k f _⟩,?_⟩
          · simp only [begin];omega
          · simp only [Drops,score,Node.stored,State.stored,Node.phase,begin,Nat.ne_of_gt positive,
              ↓reduceIte,Prod.lex_def]
            omega
        next => exact fallback
  | @payload _ e b h f kind valid =>
    cases kind with
    | raw => exact raw_ok valid cap q bs
    | _ => exact fallback
  | _ => exact fallback

theorem correct {u : Node} {v : View} (ok : Sim k sent u v) (q : Nat) (bs : Bits) :
    Correct k q sent (Future k v bs) (score k u bs) (step k q u bs) := by
  cases ok with
  | outer valid cap => exact outer valid cap _ _
  | inner valid cap =>
    rw [step];split
    next done => exact after_ok valid cap done _ _
    next live => exact one valid cap (Nat.pos_of_ne_zero live) _ _

end RCompress.Brotli.Micro
