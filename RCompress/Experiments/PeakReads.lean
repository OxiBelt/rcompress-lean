import RCompress.Experiments.PeakLookup

namespace RCompress.Brotli.Limit.Peak
open Wire

set_option maxRecDepth 8192

def tagBits (u : Bits) := u ++ cmdCode.word 136
def litBits (u : Bits) := u ++ litCode.word 0
def distBits (flag : Design) (u : Bits) := u ++ (distanceCode flag).word 16

variable {a b : Category} {u : Bits}

theorem cmd (flag : Design) (ok : Move a b u) (r : Bits) :
    (command (tables flag) a).run (tagBits u ++ r) = some ((req,b),r) := by
  have on : cmdCode.Active 136 := pair_ready (by decide : 136+1 < 704)
  simp only [command,tagBits,List.append_assoc,Grammar.run_bind,ok.2,Option.bind_some,
    commandLookup flag ok.1,Grammar.requireSome,Grammar.run_pure,Code.consume on,
    show 136 < 704 by decide,↓reduceIte,readLengths]

theorem lit (flag : Design) (ok : Move a b u) (t : ContextTables) (x y : UInt8) (r : Bits) :
    (literals t (tables flag) a x y [] 1).run (litBits u ++ r) = some (⟨b,0,x,[0]⟩,r) := by
  have on : litCode.Active 0 := pair_ready (by decide : 0+1 < 256)
  have load := literalLookup flag ok.1 (context_bound t 0 x y)
  rw [literals]
  simp only [litBits,List.append_assoc,Grammar.run_bind,ok.2,Option.bind_some,
    mode flag ok.1,Grammar.requireSome,Grammar.run_pure,load,Code.consume on,
    show 0 < 256 by decide,↓reduceIte]
  rfl

def action (e : Environment) (x : UInt8) : Reference :=
  ⟨16,1,2,contextID e.context 0 0 x⟩

theorem referenceRead (flag : Design) (ok : Move a b u) (e : Environment)
    (h : History) (r : Bits) :
    (reference e.context (tables flag) a h.recent req ⟨b,0,h.prior 1,[0]⟩).run (distBits flag u ++ r) =
      some ((action e (h.prior 1),b),r) := by
  have on : (distanceCode flag).Active 16 := pair_ready (extent flag).2.2
  simp only [reference,distBits,List.append_assoc,show req.implicitDistance = false by rfl,
    Bool.false_eq_true,↓reduceIte,Grammar.run_bind,ok.2,Option.bind_some,
    show req.copy = 2 by rfl,distanceLookup flag ok.1,Grammar.requireSome,Grammar.run_pure,
    Code.consume on,readDistance,mode flag ok.1]
  rfl

def categories (a : Category) := Categories.mk a a a

def unitBits (flag : Design) (u : Bits) := tagBits u ++ (litBits u ++ distBits flag u)

theorem unit (flag : Design) (e : Environment) (h : History) (ok : Move a b u)
    {n : Nat} (lo : 1 < n) :
    (plan e (tables flag) (categories a) h n).accepts
      ⟨[0],some (action e (h.prior 1)),categories b⟩ (unitBits flag u) := by
  have dist := referenceRead flag ok e h []
  rw [List.append_nil] at dist
  apply accept_of_run
  simp only [plan,instruction,categories,unitBits,Grammar.run_bind,cmd flag ok,Option.bind_some,
    show req.insert = 1 from rfl,show ¬1 > n by omega,↓reduceIte,lit flag ok,
    Nat.ne_of_lt lo,dist,Grammar.run_pure]

end RCompress.Brotli.Limit.Peak
