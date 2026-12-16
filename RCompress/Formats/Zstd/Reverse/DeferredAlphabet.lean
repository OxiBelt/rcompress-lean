import RCompress.Formats.Zstd.Reverse.DeferredWitness
import RCompress.Formats.Zstd.Reverse.AnchorAdjacency
import RCompress.Algorithms.Waves.TransferWitness

namespace RCompress.Zstd.Backward.Deferred.Pattern
open LZ

def Fits (s : Pattern) (cap : Nat) :=
  ∀ d ∈ s.targets, 0 < d ∧ d ≤ cap

def bytes (ts : List Token) := (ts.map Token.size).sum

def Simple (cap : Nat) (ts : List Token) :=
  ∀ t ∈ ts, t = .lit 0 ∨ ∃ d, 0 < d ∧ d ≤ cap ∧ t = .copy d 3

variable {s : Pattern} {cap : Nat}

set_option maxHeartbeats 3200000 in
theorem witness_fits (ok : s.Valid) (fit : s.Fits cap) :
    Simple cap s.witness ∧ bytes s.witness ≤ 19 ∧ Anchor.normal s.witness := by
  cases s
  case' one _ x t => cases x <;> cases t
  case' two _ _ x y t => cases x <;> cases y <;> cases t
  case' three _ _ _ x y z t f => cases x <;> cases y <;> cases z <;> cases t <;> cases f
  all_goals
    simp [Fits,Valid,targets] at ok fit
    simp [witness,single,mark,trailing,Simple,bytes,Token.size,Anchor.normal,Anchor.apart]
    all_goals grind

theorem emit {ts : List Token} (simple : Simple cap ts) (small : cap ≤ 131071)
    {i : Nat} (room : cap ≤ i) :
    Expands Group.limits (List.replicate i 0) ts (List.replicate (bytes ts) 0) := by
  induction ts generalizing i with
  | nil => exact .nil _
  | cons t ts ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp simple
    have more := ih rest (i := i+t.size) (by omega)
    rw [← List.replicate_append_replicate] at more
    rw [show bytes (t::ts) = t.size+bytes ts by rfl,← List.replicate_append_replicate]
    apply Expands.cons _ more
    rcases one with rfl|⟨d,positive,limit,rfl⟩
    · rfl
    · exact ⟨⟨show d ≤ 131071 by omega,by decide,by decide,by decide⟩,List.length_replicate,
        Wave.Direct.Shape.zeros positive (by omega) _⟩

theorem legal_suffix (ok : s.Valid) (fit : s.Fits cap) (small : cap ≤ 131071) :
    ∃ ts v, ts.length ≤ 9 ∧ v.length ≤ 19 ∧ Anchor.normal ts ∧
      Expands Group.limits (List.replicate cap 0) ts v ∧ pending ts = s.book := by
  obtain ⟨basic,short,normal⟩ := witness_fits ok fit
  have eq := (exact s.witness).2
  rw [realize ok] at eq
  exact ⟨_,_,enough _,by rw [List.length_replicate];exact short,normal,
    emit basic small (Nat.le_refl _),eq.symm⟩

theorem embedded (ok : s.Valid) (fit : s.Fits cap) (small : cap+19 ≤ 131072) :
    ∃ head ts v, Expands Group.limits [] (head++ts) v ∧ v.length ≤ 131072 ∧
      Anchor.normal ts ∧ pending ts = s.book := by
  obtain ⟨ts,out,_,short,normal,parse,eq⟩ := legal_suffix ok fit (by omega)
  let head := List.replicate cap (0 : UInt8)
  exact ⟨head.map Token.lit,ts,head++out,expands_append.mpr ⟨head,out,LZ.literals ..,parse,rfl⟩,
    by rw [List.length_append];unfold head;rw [List.length_replicate];omega,normal,eq⟩

end RCompress.Zstd.Backward.Deferred.Pattern
