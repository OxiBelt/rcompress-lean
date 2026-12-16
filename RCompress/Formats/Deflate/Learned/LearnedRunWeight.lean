import RCompress.Formats.Deflate.Learned.LearnedRunHeader

namespace RCompress.Deflate.Learned.Run
open LZ Wave Wave.Joint

def count : List Token → Nat
  | [] => 0
  | .lit _ :: ts => count ts
  | .copy _ _ :: ts => count ts + 1

def Allowed (ts : List Token) := ∀ t ∈ ts, t = .lit 0 ∨ t = .copy 1 10

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem onlyTen (fresh : Bool) :
    (List.range' 3 256).all (fun n =>
      decide (0 < PrefixCode.width (widths fresh) (lengthSymbol n) → n = 10)) := by
  cases fresh <;> decide +kernel

variable {fresh : Bool} {ts : List Token} {h out : Bytes}

theorem mass (valid : Expands limits h ts out) (allZero : ∀ u ∈ out, u = 0)
    (supported : (book fresh).Supported ts) (fits : Rebase.required ts ≤ 1) (z : Nat) :
    Allowed ts ∧ 10*count ts ≤ out.length ∧
      Reprice.paid (table fresh) z ts + count ts = out.length := by
  induction valid with
  | nil => exact ⟨by simp [Allowed],Nat.le_refl _,rfl⟩
  | @cons h t ts first rest ok next ih =>
    have ⟨head,tail⟩ := ready_cons.mp supported
    have ⟨hi,remaining⟩ := split_history.mp fits
    have ⟨zeros,more⟩ := List.forall_mem_append.mp allZero
    obtain ⟨terms,limit,cost⟩ := ih more tail remaining
    rw [Allowed,List.forall_mem_cons,List.length_append,Reprice.paid,Bellman.sum_cons]
    unfold Reprice.paid at cost
    cases t with
    | lit u =>
      have eq : first = [u] := ok
      have zero := zeros u (by rw [eq];simp)
      subst first u
      rw [count,(charges fresh z).1,List.length_singleton]
      exact ⟨⟨.inl rfl,terms⟩,by omega,by omega⟩
    | copy d n =>
      obtain ⟨lo,le,pos,_,active,_⟩ := head
      have small : d ≤ 1 := of_decide_eq_true hi
      have ln := ok.2.1
      have eq : n = 10 := of_decide_eq_true (List.all_eq_true.mp (onlyTen fresh) n
        (List.mem_range'_1.mpr ⟨lo,by omega⟩)) active
      rw [eq,show d = 1 by omega,count,(charges fresh z).2]
      exact ⟨⟨.inr rfl,terms⟩,by omega,by omega⟩

theorem cost {wire : Bytes} {bits issues : Nat}
    (ok : Physical (book fresh) (query fresh) wire ts bits issues) :
    Allowed ts ∧ count ts ≤ 7 ∧ bits+count ts = 232 := by
  obtain ⟨spell,ops,prog,_⟩ := ok
  have ⟨valid,live⟩ := spell.legal
  have cap := prog.required_le
  rw [(layout fresh).2.1] at cap
  have eq : (query fresh).source.length = size fresh := List.length_replicate
  have zeros : ∀ u ∈ (query fresh).source, u = 0 :=
    fun _ h => (List.mem_replicate.mp h).2
  have ⟨allowed,small,price⟩ := mass valid zeros live cap (Reprice.hard (query fresh).source)
  have fixed := (layout fresh).1
  have high : size fresh ≤ 71 := by cases fresh <;> decide
  have total := spell.size.1.trans (Model.price live (query fresh)).symm
  change bits = Reprice.paid (table fresh) _ ts + (book fresh).fixed at total
  exact ⟨allowed,by omega,by omega⟩

end RCompress.Deflate.Learned.Run
