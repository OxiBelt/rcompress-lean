import RCompress.Spec.FirstLiteral

namespace RCompress.Brotli.Micro
open Wire

variable {t : Tail} {h : History} {a : Category} {x y : UInt8}
  {bs r : Bits} {s : Resume.Stage} {v : Reference} {f : Resume.Effect} {k : Nat}

theorem addSize (h : History) (e : Environment)
    (ok : Resume.checkCopy e h.bytes.size v k = some f) :
    (f.commit e h).bytes.size = h.bytes.size+f.length := by
  have prep : Resume.prepare e h.bytes.size k ⟨[],some v,{}⟩ = some f := ok
  simpa [History.put] using Resume.commit_size h prep

theorem completed (hit : t.done h a x y bs = some (s,r)) :
    h.bytes.size ≤ s.produced ∧ s.demand = h.bytes.size+t.budget := by
  unfold Tail.done at hit
  split at hit
  next empty =>
    cases hit
    simp [Resume.Stage.demand,Resume.Stage.produced,empty]
  next =>
    obtain ⟨⟨⟨v,d⟩,ys⟩,_,more⟩ := Option.bind_eq_some_iff.mp hit
    dsimp only at more;split at more
    next =>
      obtain ⟨_,ok,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      have fits := (Resume.check_bounds ok).1
      simp only [Resume.Stage.produced,Resume.Stage.demand,addSize h _ ok]
      omega
    next => contradiction

theorem size (hit : t.eval h bs = some (s,r)) :
    h.bytes.size+t.remaining ≤ s.produced ∧ s.demand = h.bytes.size+t.remaining+t.budget := by
  obtain ⟨⟨ins,tail⟩,valid,result⟩ := Option.bind_eq_some_iff.mp hit
  have length : ins.bytes.length = t.remaining := by simpa using literals_count valid
  simpa only [History.put,Array.size_append,List.size_toArray,length] using completed result

def Tail.outcome (t : Tail) (k : Nat) (h : History) (bs : Bits) := do
  let (s,r) ← t.eval h bs
  if s.demand ≤ k then (Resume.pump k s r).finish else none

theorem began {c : Coding} {q : Command} {b : Categories} {i : Category} {e : Environment}
    {n : Nat} {ys : Bits} (pos : 0 < q.insert) (fits : q.insert ≤ n)
    (tag : (command c b.commands).run bs = some ((q,i),ys)) (last : Bool) :
    (Resume.pump k (.body e h last c b n) bs).finish =
      (begin e c last b n q i).outcome k h ys := by
  have eq := start (e := e) (h := h) (by omega : 0 < n) fits tag last
  rw [Tail.outcome]
  cases seen : (begin e c last b n q i).eval h ys with
  | none =>
    rw [seen] at eq
    rw [Resume.pump_none eq];rfl
  | some pair =>
    obtain ⟨u,z⟩ := pair
    have low := (size seen).1
    change h.bytes.size+q.insert ≤ u.produced at low
    have go : Resume.moves (.body e h last c b n) u bs z :=
      Resume.moves_iff.mpr (.inl (by change h.bytes.size < u.produced;omega))
    rw [seen] at eq
    rw [Resume.pump_step eq]
    simp only [go,and_true,Option.bind_eq_bind,Option.bind_some]
    split <;> rfl

end RCompress.Brotli.Micro
