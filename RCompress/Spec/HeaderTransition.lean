import RCompress.Cost.InputBound
import RCompress.Formats.Brotli.Staged.MixRead

namespace RCompress.Brotli.Micro.Split
open Wire Rolling

structure AtCode (k : Nat) where
  env : Environment
  bank : Bank
  last : Bool
  count : Nat
  ready : Ready k (.outer (.payload env bank last (.coded count)))

abbrev Fields := Categories × Coding

variable {k w : Nat} {a : AtCode k} {h : History} {c : Coding}
  {s : Categories} {sent : Bytes} {bs r : Bits}

def AtCode.node (a : AtCode k) := Node.outer (.payload a.env a.bank a.last (.coded a.count))
def AtCode.before (a : AtCode k) (h : History) :=
  Resume.Stage.payload a.env h a.last (.coded a.count)
def AtCode.after (a : AtCode k) (h : History) (s : Categories) (c : Coding) :=
  Resume.Stage.body a.env h a.last c s a.count
def AtCode.live (a : AtCode k) (sent : Bytes) (h : History) :=
  a.bank.Valid (capacity a.env) sent h ∧ h.bytes.size+a.count ≤ k

def AtCode.body (a : AtCode k) (s : Categories) (c : Coding) (r : Bits) : Cursor k :=
  ⟨.outer (.body a.env a.bank a.last c s a.count),r,by
    obtain ⟨_,_,rel⟩ := a.ready
    cases rel with
    | outer ok cap =>
      cases ok with
      | payload b => exact ⟨_,_,.outer (.body b) cap⟩⟩

theorem AtCode.resumed (ok : a.live sent h) (s : Categories) (c : Coding) (r : Bits) :
    Sim k sent (a.body s c r).node (.outer (a.after h s c)) := .outer (.body ok.1) ok.2

theorem noHeader (miss : (coding a.env.large).run bs = none) :
    result k (.outer (a.before h)) bs = none := by
  have failed : Resume.read (a.before h) bs = none := by
    change ((coding a.env.large).run bs).map _ = none
    rw [miss];rfl
  rw [result,Resume.pump_none failed];rfl

theorem withHeader (ok : a.live sent h)
    (got : (coding a.env.large).run bs = some ((s,c),r)) :
    result k (.outer (a.before h)) bs = result k (.outer (a.after h s c)) r := by
  obtain ⟨word,parsed,rfl⟩ := (Grammar.run_iff ..).mp got
  have legal : Resume.Step 0 (a.before h) (a.after h s c) word := .codes parsed
  have hit : Resume.read (a.before h) (word++r) = some (a.after h s c,r) := by
    change ((coding a.env.large).run _).map _ = _
    rw [got];rfl
  have progress : Resume.moves (a.before h) (a.after h s c) (word++r) r = true := by
    apply Decidable.byContradiction
    intro nope
    have same := (Resume.self legal nope).1
    contradiction
  rw [result,result,Resume.pump_more hit ok.2 progress]

theorem silence (ok : a.live sent h) (idle : Quiet k bs (.outer (a.before h))) :
    (coding a.env.large).run bs = none := by
  cases hit : (coding a.env.large).run bs with
  | none => rfl
  | some pair =>
    obtain ⟨⟨s,c⟩,r⟩ := pair
    obtain ⟨front,parsed,eq⟩ := (Grammar.run_iff ..).mp hit
    have same := (idle (a.after h s c) front r (.codes parsed) eq ok.2).1
    contradiction

end RCompress.Brotli.Micro.Split
