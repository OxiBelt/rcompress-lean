import RCompress.Algorithms.OpenBuild

namespace RCompress.Deflate.Allocate
open Collect

def assign (cap extra : Nat) (ts : List Ticket) :=
  create cap ts (Marginal.solve (costs ts) extra)

def choose (blockCap changeCap : Nat) (ts : List Ticket) :=
  let need := mandatory ts
  if blockCap = 0 ∨ changeCap < need then none else
    assign blockCap (changeCap-need) ts

def plan (blockCap changeCap : Nat) (fs : List Entry) :=
  choose blockCap changeCap (offers blockCap fs)

structure Optimal (cap : Nat) (fs : List Entry) (k : Nat) (es : List Segment) : Prop where
  count : es.length = fs.length
  valid : Open cap fs (transmit es) (edits es)
  used : edits es = mandatory (offers cap fs)+min k (Marginal.above 0 (costs (offers cap fs)))
  price : (transmit es).length + Marginal.optimum (costs (offers cap fs)) k = baseline (offers cap fs)
  best : ∀ b z, Open cap fs b z → z ≤ mandatory (offers cap fs)+k →
    (transmit es).length ≤ b.length

variable {cap limit : Nat} {fs : List Entry} {es : List Segment}

theorem realizes (c : 0 < cap) (ok : Inputs fs) (k : Nat) :
    ∃ es, assign cap k (offers cap fs) = some es ∧ Optimal cap fs k es := by
  let gs := costs (offers cap fs)
  let cut := (Marginal.train gs).cut k
  have size : (Marginal.solve gs k).length = fs.length := by
    have length : gs.length = fs.length := by simp [gs,costs,offers]
    exact (Marginal.marked cut.fee cut.ties gs).trans length
  have positive : ∀ g ∈ Marginal.select gs (Marginal.solve gs k), 0 < g :=
    Marginal.positive cut.fee cut.ties gs
  obtain ⟨ys,hit,count,assembled,used,cost⟩ := generate c ok size positive
  have amount := (Marginal.optimal (inputPrices ok c) k).2.1
  refine ⟨_,hit,⟨count,assembled,used.trans
    (congrArg (mandatory (offers cap fs)+·) amount),cost,?_⟩⟩
  intro b z other bound
  have le := other.lower c ok bound
  change (transmit ys).length+Marginal.optimum (costs (offers cap fs)) k =
    baseline (offers cap fs) at cost
  omega

theorem selected (ok : Inputs fs) (hit : plan cap limit fs = some es) :
    let need := mandatory (offers cap fs)
    0 < cap ∧ need ≤ limit ∧ edits es ≤ limit ∧ Optimal cap fs (limit-need) es := by
  rw [plan,choose] at hit
  split at hit
  next => contradiction
  next live =>
    have c : 0 < cap := by omega
    obtain ⟨_,pick,valid⟩ := realizes c ok (limit-mandatory (offers cap fs))
    rw [hit,Option.some.injEq] at pick
    subst_vars
    exact ⟨c,by omega,by rw [valid.used];omega,valid⟩

theorem admission (c : 0 < cap) (ok : Inputs fs) :
    (∃ es, plan cap limit fs = some es) ↔
      ∃ b z, Open cap fs b z ∧ z ≤ limit := by
  constructor
  · rintro ⟨es,hit⟩
    obtain ⟨_,_,fits,opt⟩ := selected ok hit
    exact ⟨_,_,opt.valid,fits⟩
  · rintro ⟨b,z,possible,le⟩
    have := possible.required c ok
    rw [plan,choose,ite_eq_right (by omega)]
    obtain ⟨_,hit,_⟩ := realizes c ok (limit-mandatory (offers cap fs))
    exact ⟨_,hit⟩

end RCompress.Deflate.Allocate
