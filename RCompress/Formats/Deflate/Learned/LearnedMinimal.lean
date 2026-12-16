import RCompress.Formats.Deflate.Learned.LearnedRounding

namespace RCompress.Deflate.Learned.Round
open LZ Wave Wave.Joint

theorem literals_only {h out : Bytes} {ts : List Token}
    (legal : Expands limits h ts out) (short : h.length+out.length ≤ 3) :
    ts = out.map Token.lit := by
  induction legal with
  | nil => rfl
  | @cons h t ts first rest ok _ ih =>
    rw [List.length_append] at short
    have step := ih (by rw [List.length_append];omega)
    cases t with
    | lit u =>
      change first = [u] at ok
      rw [step,ok]
      rfl
    | copy d n =>
      have pos : 0 < d := ok.2.2.1
      have available := ok.2.2.2.1
      have len := ok.2.1
      have small : 3 ≤ n := ok.1.2.2.1
      omega

variable {b : Model} {r : Request} {dom : Domain} {p q : Price}

theorem uniform (short : r.history.length+r.source.length ≤ 3)
    (one : BitPrice b r dom p) (two : BitPrice b r dom q) :
    p.1 = q.1 := by
  obtain ⟨_,_,_,a,_⟩ := one
  obtain ⟨_,_,_,c,_⟩ := two
  rw [a.size.1,c.size.1,literals_only a.legal.1 short,literals_only c.legal.1 short]

theorem stable (short : r.history.length+r.source.length ≤ 3)
    (best : Project.Minimal (BitPrice b r dom) p) :
    Project.Minimal (BytePrice b r dom) (roundPrice p) := by
  refine ⟨rounded.mpr ⟨_,best.1,rfl⟩,?_⟩
  intro q seen le
  obtain ⟨z,valid,rfl⟩ := rounded.mp seen
  have eq := best.2 z valid ⟨Nat.le_of_eq (uniform short valid best.1),le.2⟩
  rw [eq]

def Lost (b : Model) (r : Request) (dom : Domain) :=
  ∃ p, Project.Minimal (BitPrice b r dom) p ∧
    ¬ Project.Minimal (BytePrice b r dom) (roundPrice p)

theorem example_loss : Lost studyBook request request.work.domain :=
  ⟨(122,2),(trade _).mpr (.inr rfl),fun h => by
    have bad := (rounded_trade _).mp h
    have := congrArg Prod.snd bad
    contradiction⟩

theorem sharp :
    (∀ b r dom, Lost b r dom → 4 ≤ r.history.length+r.source.length) ∧
    ∃ b r, r.history = [] ∧ r.source.length = 4 ∧ Lost b r r.work.domain := by
  refine ⟨?_,studyBook,request,rfl,rfl,example_loss⟩
  rintro b r dom ⟨p,good,fail⟩
  exact Nat.le_of_not_gt (fun short => fail (stable (by omega) good))

end RCompress.Deflate.Learned.Round
