import RCompress.Formats.Zstd.Reverse.ChoiceExecution
import RCompress.Algorithms.Waves.PriceProjection
import RCompress.Algorithms.Waves.DirectOracle

namespace RCompress.Zstd.Backward.Search
open LZ Wave Wave.Joint

/-- Charge the existing writer directly, independently of the
    reverse implementation or its internal state. -/
def serialize (ts : List Token) (vs : List Nat) :=
  Literals.store (Group.pool ts) ++ Group.pack (retag (Group.groups 0 ts) vs)

def Physical (r : Query) (domain : Domain) (p : Price) :=
  ∃ ts, domain ts ∧ ∃ vs t, Realizes r.start (asks 0 ts) vs t ∧
    (serialize ts vs).length = p.1 ∧
      ∃ ops, Rebase.Program r.task.work.cap ts ops ∧
      ∃ tasks, Schedule [Direct.mode r.task.width] ops tasks ∧ tasks.length = p.2

def chosen (xs : List AnswerRow) := Project.prune Search.view xs

variable {r : Query} {domain : Domain} {xs : List AnswerRow} {x : AnswerRow} {p : Price}

theorem wire (xs : List Tagged) : Backward.body xs = serialize (tokens xs) (offsets xs) := by
  rw [Backward.body,serialize,tagged]

theorem selected (hit : x ∈ chosen xs) : x ∈ xs :=
  ((Project.order Search.view).basic _).valid _ hit

theorem allowed (ok : Valid r domain x) (source : Sound domain Group.limits [] r.task.source)
    (small : r.task.source.length ≤ 131072) : Physical r domain (Search.view x) := by
  obtain ⟨bare,live,_⟩ := unpack ok source
  have body := (delivery ok source small noTracks).2.1
  rw [payload,wire,bare] at body
  have realized := erase live
  rw [bare] at realized
  obtain ⟨legal,_,_,prog,run,n⟩ := ok
  exact ⟨_,legal,_,_,realized,body,_,prog,_,run,n⟩

theorem reach (source : Sound domain Group.limits [] r.task.source)
    (small : r.task.source.length ≤ 131072) (possible : Physical r domain p) :
    ∃ b, b/8 = p.1 ∧ Attained r.engine domain r.task.width r.task.work.cap (b,p.2) := by
  obtain ⟨ts,legal,vs,t,assignment,len,plans⟩ := possible
  obtain ⟨ok,values⟩ := recover_path assignment
  have live : Expands Group.limits [] (tokens (fill ts vs)) r.task.source := by
    rw [tokens_fill];exact source _ legal
  have eq := stored live ok small
  rw [wire,tokens_fill,values,len] at eq
  refine ⟨_,eq,_,legal,?_,plans⟩
  exact (Search.exact (source _ legal)).mpr ⟨_,t,tokens_fill ..,ok,rfl⟩

theorem covers (source : Sound domain Group.limits [] r.task.source)
    (small : r.task.source.length ≤ 131072)
    (ok : Answer r.engine domain r.task.width r.task.work.cap xs) :
    ∀ p, Physical r domain p → ∃ x ∈ xs, Under (Search.view x) p := by
  intro q possible
  obtain ⟨b,price,attain⟩ := reach source small possible
  obtain ⟨x,hit,bits,issues⟩ := ok.covers _ attain
  exact ⟨x,hit,Nat.le_trans (Nat.div_le_div_right bits) (Nat.le_of_eq price),issues⟩

theorem optimal (source : Sound domain Group.limits [] r.task.source)
    (small : r.task.source.length ≤ 131072)
    (ok : Answer r.engine domain r.task.width r.task.work.cap xs) :
    p ∈ (chosen xs).map Search.view ↔ Project.Minimal (Physical r domain) p :=
  Project.exact _ (fun _ hit => allowed (ok.valid _ hit) source small) (covers source small ok)

end RCompress.Zstd.Backward.Search
