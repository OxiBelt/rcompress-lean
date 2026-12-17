import RCompress.Algorithms.Checkpoint.ShortestBase

namespace RCompress.LZ.Checkpoint.Variable
open Credit

def Supported (p : Limits) (ts : List Token) :=
  (∀ t ∈ ts, Inside p.minLength p.maxLength t) ∧ (Credit.bill ts).reach ≤ p.window

def canonical (r : Nat) (ts : List Token) (h : Bytes) :=
  retain (max (Credit.bill ts).seed (residual r ts)) h

variable {p : Limits} {ts : List Token} {h x : Bytes} {r : Nat}

theorem fromValid (ok : Expands p h ts x) : Supported p ts := by
  obtain ⟨kinds,_,dist⟩ := possible.mp ⟨_,ok⟩
  exact ⟨kinds,dist⟩

theorem canRun (supports : Supported p ts) (low : (Credit.bill ts).seed ≤ h.length) :
    ∃ x, Expands p h ts x := possible.mpr ⟨supports.1,low,supports.2⟩

theorem normalize (supports : Supported p ts) (low : (Credit.bill ts).seed ≤ h.length) (r : Nat) :
    observe p r h ts = observe p r (canonical r ts h) ts ∧
    (canonical r ts h).length = span h.length r ts ∧
    (Credit.bill ts).seed ≤ (canonical r ts h).length := by
  obtain ⟨x,ok⟩ := canRun supports low
  rw [canonical,shortest ok,retain_length,span]
  omega

theorem narrow (cut : residual r ts ≤ (Credit.bill ts).seed)
    (low : (Credit.bill ts).seed ≤ h.length) :
    (canonical r ts h).length = (Credit.bill ts).seed := by
  rw [canonical,retain_length,Nat.max_eq_left cut,Nat.min_eq_left low]

theorem wide (cut : (Credit.bill ts).seed ≤ residual r ts) (h : Bytes) :
    canonical r ts h = retain (residual r ts) h := by
  rw [canonical,Nat.max_eq_right cut]

end RCompress.LZ.Checkpoint.Variable
