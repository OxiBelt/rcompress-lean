import RCompress.Algorithms.Demand.DemandStep

namespace RCompress.LZ.Demand

abbrev Reverse := List (Nat × Token)

/-- Validate references and tag tokens with absolute starts before
    performing the backwards demand pass. -/
def scan (p : Limits) (limit : Nat) : Nat → List Token → Reverse → Option (Nat × Reverse)
  | b, [], pending => if b ≤ limit then some (b,pending) else none
  | b, t::ts, pending =>
    if b+t.size ≤ limit then
      match t with
      | .lit _ => scan p limit (b+t.size) ts ((b,t)::pending)
      | .copy d n =>
        if Range p d n ∧ 0 < d ∧ d ≤ b then scan p limit (b+t.size) ts ((b,t)::pending)
        else none
    else none

def tag : Nat → List Token → Reverse
  | _, [] => []
  | b, t::ts => tag (b+t.size) ts ++ [(b,t)]

variable {p : Limits} {limit b i : Nat} {h out : Bytes} {ts : List Token} {pending todo : Reverse}

theorem scan_iff :
    scan p limit h.length ts pending = some (i,todo) ↔
      ∃ out, Expands p h ts out ∧ i = h.length+out.length ∧ i ≤ limit ∧
        todo = tag h.length ts ++ pending := by
  induction ts generalizing h pending with
  | nil => simp [scan,tag];grind
  | cons t ts ih =>
    constructor
    · intro hit
      have first : ∃ a, Step p h t a ∧
          scan p limit (h++a).length ts ((h.length,t)::pending) = some (i,todo) := by
        cases t with
        | lit x =>
          simp only [scan] at hit;split at hit
          next => exact ⟨[x],rfl,by rw [List.length_append];exact hit⟩
          next => contradiction
        | copy d n =>
          simp only [scan] at hit
          split at hit
          next =>
            split at hit
            next ok =>
              exact ⟨periodic h d n,⟨ok.1,periodic_length,periodic_spec ok.2.1 ok.2.2⟩,
                by rw [List.length_append,periodic_length];exact hit⟩
            next => contradiction
          next => contradiction
      obtain ⟨a,step,next⟩ := first
      obtain ⟨rest,more,len,hi,eq⟩ := ih.mp next
      refine ⟨_,.cons step more,?_,hi,?_⟩
      · simpa only [List.length_append,Nat.add_assoc] using len
      · simpa only [List.length_append,step.size,tag,List.append_assoc,List.singleton_append] using eq
    · rintro ⟨_,exp,rfl,hi,rfl⟩
      cases exp with
      | @cons _ _ _ a rest step more =>
        have next := (ih (h := h++a) (pending := (h.length,t)::pending)).mpr
          ⟨rest,more,by simp [Nat.add_assoc],hi,by simp [tag,step.size]⟩
        rw [tag,List.append_assoc,List.singleton_append] at next ⊢
        have room : h.length+t.size ≤ limit := by
          rw [List.length_append] at hi;rw [← step.size];omega
        rw [List.length_append,step.size] at next
        cases t with
        | lit => rw [scan,ite_eq_left room];exact next
        | copy d n =>
          have ok : Range p d n ∧ 0 < d ∧ d ≤ h.length := ⟨step.1,step.2.2.1,step.2.2.2.1⟩
          simp only [scan,room,ok,and_self,↓reduceIte]
          exact next

end RCompress.LZ.Demand
