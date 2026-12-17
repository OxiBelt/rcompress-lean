import RCompress.Algorithms.Checkpoint.CompactRestore

namespace RCompress.LZ.Checkpoint
open Credit

inductive Method where
  | window | suffix | union | shifted
  deriving Repr,BEq,DecidableEq

def methods : List Method := [.window,.suffix,.union,.shifted]

def ordinary (w n r : Nat) (ts : List Token) : Layout :=
  ⟨span n r ts,unionList (live n r ts) (plan w ts 0 {}).toList⟩

def recoverWith (w r : Nat) (a : Array UInt8) (ts : List Token) : Method → Bytes
  | .window => retain w a.toList
  | .suffix => retain (span a.size r ts) a.toList
  | .union => let l := ordinary w a.size r ts; l.openKey (l.save a)
  | .shifted => let l := arrange a.size r (Credit.bill ts) ts; l.openKey (l.save a)

variable {p : Limits} {a : Array UInt8} {x : Bytes} {ts : List Token} {r : Nat}

theorem sameLayout (ok : Expands p a.toList ts x) (r : Nat) :
    ordinary p.window a.size r ts = arrange a.size r (Credit.bill ts) ts := by
  rw [ordinary,planned ok,layoutEq ok];rfl

theorem feasible (ok : Expands p a.toList ts x) (cap : r ≤ p.window) (m : Method) :
    observe p r a.toList ts = observe p r (recoverWith p.window r a ts m) ts := by
  cases m with
  | window =>
    rw [recoverWith,shortest ok]
    have dist := seedBound ts
    have high := (possible.mp ⟨_,ok⟩).2.2
    unfold span residual
    omega
  | suffix =>
    rw [recoverWith,shortest ok,Array.length_toList]
    exact Nat.le_refl _
  | union =>
    rw [recoverWith,sameLayout ok]
    exact layoutRestore ok r
  | shifted => exact layoutRestore ok r

end RCompress.LZ.Checkpoint
