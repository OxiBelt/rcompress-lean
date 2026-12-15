import RCompress.Cost.GapWire
import RCompress.Cost.EndpointCharge

namespace RCompress.Deflate.Surplus
open LZ Wire

def Low (x : UInt8) := x.toNat < 14

def Narrow (t : Token) :=
  match t with
  | .lit x => Low x
  | .copy .. => True

theorem alphabet (k : Nat) : ∀ t ∈ symbols k false, Narrow t := by
  intro t mem
  rcases List.mem_append.mp mem with lit|matchPart
  · obtain ⟨x,seen,rfl⟩ := List.mem_map.mp lit
    obtain ⟨i,within,eq⟩ := List.mem_flatMap.mp seen
    have cap := List.mem_range.mp within
    rw [List.eq_of_mem_replicate eq,Narrow,Low,UInt8.toNat_ofNat']
    omega
  · rcases List.mem_append.mp matchPart with head|last
    · rw [List.eq_of_mem_replicate head];trivial
    · rw [List.mem_singleton.mp last];trivial

theorem all_low {h out : Bytes} {ts : List Token} (run : Expands limits h ts out)
    (seed : ∀ x ∈ h, Low x) (allowed : ∀ t ∈ ts, Narrow t) : ∀ x ∈ out, Low x := by
  induction run with
  | nil => simp
  | @cons h t ts a y step rest ih =>
    obtain ⟨one,others⟩ := List.forall_mem_cons.mp allowed
    have first : ∀ x ∈ a, Low x := by
      cases t with
      | lit b =>
        have eq : a = [b] := step
        subst a;simpa using (show Low b from one)
      | copy d n =>
        intro x mem
        have eq := step.2.2.unique.trans
          (periodic_eq_scalar (n := a.length) step.2.2.1 step.2.2.2.1).symm
        rw [eq,periodic] at mem
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
        have lt := (origin_safe step.2.2.1 step.2.2.2.1 i).2
        rw [lane,List.getElem?_eq_getElem lt,Option.getD_some]
        exact seed _ (List.getElem_mem _)
    exact List.forall_mem_append.mpr ⟨first,ih (List.forall_mem_append.mpr ⟨seed,first⟩) others⟩

theorem endpoints (ts : List Token) (out : Bytes) (low : ∀ x ∈ out, Low x) :
    ∀ x ∈ Last.added ts out, Low x := by
  induction ts generalizing out with
  | nil => simp [Last.added]
  | cons t ts ih =>
    have tail := ih (out.drop t.size) (fun _ h => low _ (List.mem_of_mem_drop h))
    cases t with
    | lit => exact tail
    | copy d n =>
      rw [Last.added]
      split
      next =>
        refine List.forall_mem_cons.mpr ⟨?_,tail⟩
        rw [Last.ending]
        cases e : out[257]? with
        | none => exact show Low 0 by unfold Low;decide +kernel
        | some v => exact low _ (List.mem_of_getElem? e)
      next => exact tail

theorem low_cost {x : UInt8} (ok : Low x) :
    0 < PrefixCode.width (books true).literals x.toNat ∧
      PrefixCode.width (books true).literals x.toNat ≤ 14 := by
  have all : ∀ i ∈ List.range 14, 0 < PrefixCode.width (books true).literals i ∧
      PrefixCode.width (books true).literals i ≤ 14 := by decide +kernel
  exact all _ (List.mem_range.mpr ok)

end RCompress.Deflate.Surplus
