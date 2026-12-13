import RCompress.Spec.BurstActions
import RCompress.Experiments.SixQuestions
import RCompress.Spec.DelayedBooks

namespace RCompress.Brotli.Encode.Optimal.Burst.Exhibit
open Cache LZ Wire PrefixCode

def startBytes := List.replicate 4 (65 : UInt8)

def itinerary : List Phrase :=
  [.back startBytes 4 2,.back [] 5 2,.back [] 5 2,.back [] 5 2,
   .back [] 4 2,.back [] 4 2,.back [] 4 2,.back [] 4 2]

def ref (d : Nat) (push : Bool) :=
  if push then numeric (Config.params {}) d else Index.mk 0 0

def entry (i : Slot) : List Packet :=
  let a := fun (k : Bool) => ordinaryPacket [] 2 (ref 4 k)
  let b := fun (k : Bool) => ordinaryPacket [] 2 (ref 5 k)
  [ordinaryPacket startBytes 2 (ref 4 (i == 6)),b true,b (i == 2 || i == 4 || i == 5),
    b (i == 4),a true,a (i.val < 4),a (i.val < 2),a (i == 0)]

theorem request :
    Meaning (limits 16 2) [] itinerary (Late.repeated 20) := by
  let source := (List.replicate 4 (Token.lit 65)) ++ [4,5,5,5,4,4,4,4].map (Token.copy · 2)
  have valid : Expands (limits 16 2) [] source (Late.repeated 20) :=
    LZ.decode_iff.mp (by decide +kernel)
  exact converted valid

def runCheck (m : Config) (r : Recent) : List Phrase → List Packet → Recent → Bool
  | [],[],t => decide (r = t)
  | x::xs,y::ys,t =>
    ((options m r x).any fun a => decide (y = a)) && runCheck m (following r x y) xs ys t
  | _,_,_ => false

theorem certified {m : Config} {w : Nat} {r t : Recent} {ps : List Phrase} {qs : List Packet}
    (width : legal w) (ok : ∀ x ∈ ps, Feasible w x) (good : runCheck m r ps qs t) :
    Schedule m.params r ps qs t := by
  induction ps generalizing r qs with
  | nil =>
    cases qs <;> simp [runCheck] at good
    rw [good];exact .nil _
  | cons x xs ih =>
    cases qs with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨head,rest⟩ := List.forall_mem_cons.mp ok
      rw [runCheck,Bool.and_eq_true,List.any_eq_true] at good
      obtain ⟨⟨a,inside,eq⟩,tail⟩ := good
      rw [of_decide_eq_true eq] at tail ⊢
      exact .cons (option_sound width head inside) (ih rest tail)

set_option maxHeartbeats 1500000 in
theorem reached (i : Slot) :
    Schedule (Config.params {}) {} itinerary (entry i) (view prior i) := by
  refine certified ⟨by decide,by decide⟩ (eligible request (by decide)) ?_
  revert i
  decide +kernel

theorem separate : ((List.finRange 8).map (view prior)).Nodup := by decide +kernel

def extended := itinerary ++ [.back [] 4 2]
def incoming (x : List Nat) (i : Slot) := chosen (Columns.shared {} (bids x) prior) i

def plan (x : List Nat) (i : Slot) :=
  entry i ++ [ordinaryPacket [] 2 (incoming x i)]

theorem output : Meaning (limits 16 2) [] extended (Late.repeated 22) := by
  let source := (List.replicate 4 (Token.lit 65)) ++ [4,5,5,5,4,4,4,4,4].map (Token.copy · 2)
  have valid : Expands (limits 16 2) [] source (Late.repeated 22) :=
    LZ.decode_iff.mp (by decide +kernel)
  exact converted valid

theorem on : ∀ x ∈ rows, ∀ k ∈ [0,17,18], 0 < width (widths x) k := by decide +kernel

theorem choice {x : List Nat} (h : x ∈ rows) (i : Slot) :
    ∃ k, bill (memo {} (bids x) prior) i = some k := by
  have on17 := on x h 17 (by decide)
  let j := numeric (Config.params {}) prior.last
  have nz : j.code ≠ 0 := by decide
  have listed : j ∈ aliases {} (view prior i) prior.last :=
    List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have tag : j.code = 17 := by decide
  have fee : toll {} (bids x) j = some (width (widths x) 17 + (Config.params {}).bits 17) := by
    simp [toll,bids,Run.posted,tag,Nat.ne_of_gt on17]
  obtain ⟨k,_,yes⟩ := optimalBill nz listed fee
  exact ⟨k,yes⟩

theorem scheduled {x : List Nat} (h : x ∈ rows) (i : Slot) :
    Schedule (Config.params {}) {} extended (plan x i) (view prior (hop i)) := by
  obtain ⟨_,charged⟩ := choice h i
  have good : Feasible 16 ((Item.mk [] 2).part prior.last) := by unfold Feasible Item.part;decide
  have final := pushOK ⟨by decide,by decide⟩ good charged
  rw [plan,incoming,Columns.same]
  exact (reached i).append (.cons final (.nil _))

end RCompress.Brotli.Encode.Optimal.Burst.Exhibit
