import RCompress.Formats.Brotli.Resume.Prefix

namespace RCompress.Brotli.Resume
open Wire

/-- A pending production may already expose raw bytes, or the first
    literals of the next instruction. It may never expose a copy before
    the reference is available. -/
inductive Early (pos : Nat) (need : Nat) : Stage → Bits → Bytes → Prop where
  | raw {e h last n xs a r} : need ≤ n → (alignedLiteral pos need).accepts xs a →
    Early pos need (.payload e h last (.raw n)) (a ++ r) xs
  | inserted {e : Environment} {h : History} {last c} {cats : Categories} {k} {q : Command} {kind ins a b r} :
    (command c cats.commands).accepts (q,kind) a → need ≤ q.insert → q.insert ≤ k →
    (literals e.context c cats.literals (h.prior 1) (h.prior 2) [] need).accepts ins b →
    Early pos need (.body e h last c cats k) (a ++ (b ++ r)) ins.bytes

def peek (pos need : Nat) (s : Stage) (bs : Bits) : Option Bytes := do
  match s with
  | .payload _ _ _ (.raw n) =>
    if need ≤ n then ((alignedLiteral pos need).run bs).map Prod.fst else none
  | .body e h _ c cats k =>
    let ((q,_),r) ← (command c cats.commands).run bs
    if need ≤ q.insert ∧ q.insert ≤ k then
      let (ins,_) ← (literals e.context c cats.literals (h.prior 1) (h.prior 2) [] need).run r
      return ins.bytes
    else none
  | _ => none

variable {pos need : Nat} {s : Stage} {bs : Bits} {xs : Bytes}

theorem peek_iff : peek pos need s bs = some xs ↔ Early pos need s bs xs := by
  constructor
  · intro hit
    unfold peek at hit
    split at hit
    next =>
      split at hit
      next le =>
        obtain ⟨⟨_,_⟩,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
        obtain ⟨_,spec,rfl⟩ := (Grammar.run_iff ..).mp ok
        exact .raw le spec
      next => contradiction
    next =>
      obtain ⟨⟨⟨q,_⟩,r⟩,cmd,more⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨a,head,rfl⟩ := (Grammar.run_iff ..).mp cmd
      dsimp only at more
      split at more
      next guard =>
        obtain ⟨⟨_,_⟩,got,eq⟩ := Option.bind_eq_some_iff.mp more
        cases eq
        obtain ⟨_,lit,rfl⟩ := (Grammar.run_iff ..).mp got
        exact .inserted head guard.1 guard.2 lit
      next => contradiction
    next => contradiction
  · intro spec
    cases spec with
    | raw le h => simp [peek,le,Grammar.run_append _ h]
    | inserted cmd left right lit =>
      simp [peek,Grammar.run_append _ cmd,Grammar.run_append _ lit,left,right]

theorem Early.size (early : Early pos need s bs xs) : xs.length = need := by
  cases early with
  | raw _ h => exact h.1
  | inserted _ _ _ lit =>
    simpa using literals_count (Grammar.run_append _ lit [])

theorem Early.limited (early : Early pos need s bs xs) : s.produced+need ≤ s.demand := by
  cases early <;> simp only [Stage.demand,Stage.produced,Header.size] <;> omega

theorem padding_congr {a b : Nat} (eq : padding a = padding b) (n : Nat) :
    alignedLiteral a n = alignedLiteral b n := by simp only [alignedLiteral,eq]

theorem Early.shift {j : Nat} (early : Early pos need s bs xs) (eq : padding pos = padding j) :
    Early j need s bs xs := by
  cases early with
  | raw le h => rw [padding_congr eq] at h; exact .raw le h
  | inserted cmd a b lit => exact .inserted cmd a b lit

theorem raw_take {n : Nat} {bits : Bits} (le : need ≤ n)
    (head : (alignedLiteral pos n).accepts xs bits) :
    (alignedLiteral pos need).accepts (xs.take need)
        (List.replicate (padding pos) false ++ unpack (xs.take need)) ∧
      bits = (List.replicate (padding pos) false ++ unpack (xs.take need)) ++
        unpack (xs.drop need) := by
  obtain ⟨size,rfl⟩ := head
  exact ⟨⟨by rw [List.length_take];omega,rfl⟩,
    by rw [List.append_assoc,← unpack_append,List.take_append_drop]⟩

theorem plan_prefix {e : Environment} {c} {cats : Categories} {h : History} {k input op rest} {q : Command} {kind suffix tail ins}
    (left : need ≤ q.insert)
    (cmd : (command c cats.commands).run input = some ((q,kind),suffix))
    (lit : (literals e.context c cats.literals (h.prior 1) (h.prior 2) [] need).run suffix =
      some (ins,tail))
    (step : (plan e c cats h k).run input = some (op,rest)) : ins.bytes <+: op.literals := by
  rw [plan,instruction,Grammar.run_bind,cmd,Option.bind_some] at step
  dsimp only at step
  split at step
  next => contradiction
  next =>
    rw [Grammar.run_bind] at step
    obtain ⟨⟨full,_⟩,hit,later⟩ := Option.bind_eq_some_iff.mp step
    have pre := compatible left lit hit
    dsimp only at later
    split at later
    · cases later; exact pre
    · rw [Grammar.run_bind] at later
      obtain ⟨⟨⟨_,_⟩,_⟩,_,endEq⟩ := Option.bind_eq_some_iff.mp later
      cases endEq
      exact pre

end RCompress.Brotli.Resume
