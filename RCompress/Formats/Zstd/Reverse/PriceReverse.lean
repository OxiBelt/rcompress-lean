import RCompress.Formats.Zstd.Reverse.PriceSimulation
import RCompress.Formats.Zstd.Reverse.PricePacked
import RCompress.Formats.Zstd.Reverse.DeferredAccount

namespace RCompress.Zstd.Backward.Deferred.Reduce
open LZ

def run : List Token → Pattern × Nat
  | [] => (.nil,0)
  | t::ts =>
    let old := run ts
    let z := apply t old.1
    (z.1,z.2+old.2)

structure Simulates (ts : List Token) (p : Pattern × Nat) : Prop where
  valid : p.1.Valid
  canonical : Canonical p.1
  empty : p.1.book.isEmpty = (Joined.count ts == 0)
  price : ∀ r l, p.2 + due p.1.book r l = Deferred.finish r l ts

theorem sim (ts : List Token) : Simulates ts (run ts) := by
  induction ts with
  | nil =>
    exact ⟨by simp [run,Pattern.Valid,Pattern.targets],by trivial,rfl,fun _ _ => rfl⟩
  | cons t ts ih =>
    let z := apply t (run ts).1
    change Simulates (t::ts) (z.1,z.2+(run ts).2)
    have ⟨ok,can,empty⟩ := law ih.valid t
    refine ⟨ok,can,?_,?_⟩
    · apply empty.trans
      cases t with
      | lit b =>
        change (literal _).isEmpty = _
        simpa [literal,Joined.count] using ih.empty
      | copy => simp [Deferred.next,attach,Joined.count]
    · intro r l
      change z.2 + (run ts).2 + due z.1.book r l = _
      rw [Nat.add_comm z.2,Nat.add_assoc]
      cases t with
      | lit b =>
        exact (congrArg ((run ts).2+·) (literal_cost ih.valid b r l)).trans
          ((ih.price r (l+1)).trans (literal_rule r l b ts).symm)
      | copy d n =>
        have h := copy_cost ih.valid d n r l
        dsimp only at h
        rw [ih.empty] at h
        dsimp only [z]
        rw [h,copy_rule,← ih.price]
        omega

theorem exact_price (ts : List Token) (r : Repeats) (l : Nat) :
    (run ts).2+due (run ts).1.book r l = Seq.offsetPrice (Anchor.predict r (asks l ts)) :=
  ((sim ts).price r l).trans (Deferred.exact r l ts)

theorem valid_input {ts : List Token} {v h : Bytes} {cap : Nat}
    (ok : Expands Group.limits h ts v) (room : Wave.Rebase.required ts ≤ cap) :
    (run ts).1.Fits cap := by
  induction ok with
  | nil => simp [run,Pattern.Fits,Pattern.targets]
  | @cons h t ts a b first tail ih =>
    have active := Pattern.input (Expands.cons first tail) room
    have rest := ih (Nat.le_trans (show Wave.Rebase.required ts ≤ Wave.Rebase.required (t::ts) by
      cases t <;> simp [Wave.Rebase.required] <;> omega) room)
    change (reduce (Pattern.update t (run ts).1)).1.Fits cap
    apply within (Pattern.valid (sim ts).valid _)
    generalize (run ts).1 = x at *
    cases t <;> cases x <;>
      simp [Pattern.Fits,Pattern.targets,Pattern.update,Pattern.copy,Pattern.lit] at * <;>
      grind [Pattern.targets]

end RCompress.Zstd.Backward.Deferred.Reduce
