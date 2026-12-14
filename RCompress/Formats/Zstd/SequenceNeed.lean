import RCompress.Formats.Zstd.WindowNeed

namespace RCompress.Zstd

structure Footprint where
  need : Need
  count : Nat
  last : Repeats
  deriving Repr, DecidableEq, Inhabited

namespace Footprint

def first (q : Sequence) (p : Nat) (s : Repeats) (a : Footprint) : Footprint :=
  ⟨(Need.atMatch (p + q.literals) s.first).join a.need, q.literals + q.length + a.count, a.last⟩

/-- The geometry pass need not see a single literal or dictionary byte. -/
def probe (p : Nat) (r : Repeats) (left : Nat) : List Sequence → Option Footprint
  | [] => some ⟨.zero,left,r⟩
  | q :: qs => do
    let s ← resolve r q.literals q.offset
    if sized q ∧ q.literals ≤ left ∧ 0 < s.first then
      let a ← probe (p + q.literals + q.length) s (left-q.literals) qs
      return first q p s a
    else none

variable {p left : Nat} {r t : Repeats} {q : Sequence} {qs : List Sequence} {a : Footprint}
  {c : Context} {h pool out : Bytes}

theorem cons_iff :
    probe p r left (q :: qs) = some a ↔
      ∃ s b, Transition r q.literals q.offset s ∧ sized q ∧ q.literals ≤ left ∧ 0 < s.first ∧
        probe (p + q.literals + q.length) s (left-q.literals) qs = some b ∧
        a = first q p s b := by
  constructor
  · rw [probe]
    intro e
    obtain ⟨s,tr,rest⟩ := Option.bind_eq_some_iff.mp e
    split at rest
    next guard =>
      obtain ⟨b,got,done⟩ := Option.bind_eq_some_iff.mp rest
      cases done
      exact ⟨s,b,resolve_iff.mp tr,guard.1,guard.2.1,guard.2.2,got,rfl⟩
    next => contradiction
  · rintro ⟨s,b,tr,ok,le,pos,got,rfl⟩
    simp [probe,resolve_iff.mpr tr,ok,le,pos,got]

theorem properties (got : probe p r left qs = some a) :
    a.need.Close ∧ a.count = left + (qs.map Sequence.length).sum ∧
    (r.Positive → a.last.Positive) := by
  induction qs generalizing p r left a with
  | nil => cases got; simp [Need.zero,Need.Close]
  | cons q qs ih =>
    obtain ⟨s,b,tr,_,le,_,more,rfl⟩ := cons_iff.mp got
    obtain ⟨close,len,pos⟩ := ih more
    refine ⟨(Need.close_match ..).join close,?_,fun e => pos (tr.positive e)⟩
    simp only [first,List.map_cons,List.sum_cons]
    omega

theorem of_execution (run : Executes c r h pool qs out t) :
    ∃ a, probe h.length r pool.length qs = some a ∧
      a.need.fits c ∧ a.count = out.length ∧ a.last = t := by
  induction run with
  | last => exact ⟨_,rfl,Need.zero_fits,rfl,rfl⟩
  | @next r h lits pool q qs part rest s t size len tr allow n copy _ ih =>
    obtain ⟨b,got,ok,sz,endEq⟩ := ih
    rw [List.length_append,List.length_append,len,n] at got
    have avail := copy.2.1
    rw [List.length_append,List.length_append,len] at avail
    refine ⟨first q h.length s b,cons_iff.mpr ⟨s,b,tr,size,?_,copy.1,?_,rfl⟩,
      Need.join_fits.mpr ⟨Need.match_fits.mpr ⟨by omega,allow⟩,ok⟩,?_,endEq⟩
    · rw [List.length_append]; omega
    · rwa [List.length_append,len,Nat.add_sub_cancel_left]
    · simp [first,len,n,sz,Nat.add_assoc]

theorem realize (got : probe h.length r pool.length qs = some a) (ok : a.need.fits c) :
    ∃ out, Executes c r h pool qs out a.last ∧ out.length = a.count := by
  induction qs generalizing h r pool a with
  | nil => cases got; exact ⟨_,.last ..,rfl⟩
  | cons q qs ih =>
    obtain ⟨s,b,tr,size,le,pos,more,rfl⟩ := cons_iff.mp got
    obtain ⟨matchOk,tailOk⟩ := Need.join_fits.mp ok
    obtain ⟨avail,allow⟩ := Need.match_fits.mp matchOk
    let lits := pool.take q.literals
    let history := c.dictionary ++ h ++ lits
    let frag := LZ.periodic history s.first q.length
    have len : lits.length = q.literals := by simp [lits,le]
    have n : frag.length = q.length := LZ.periodic_length
    have copy : LZ.Copy history s.first frag :=
      LZ.periodic_spec pos (by simp only [history,List.length_append,len]; omega)
    have tail : probe (h ++ lits ++ frag).length s (pool.drop q.literals).length qs = some b :=
      by rwa [List.length_append,List.length_append,len,n,List.length_drop]
    obtain ⟨z,exec,sz⟩ := ih tail tailOk
    have run := Executes.next size len tr allow n copy exec
    unfold lits at run
    rw [List.take_append_drop] at run
    exact ⟨_,run,by simp only [List.length_append,first,← sz]; unfold lits at len; omega⟩

theorem exact (k : Nat) :
    (∃ xs s, execute c r h pool k qs = some (xs,s)) ↔
      ∃ a, probe h.length r pool.length qs = some a ∧ a.need.fits c ∧ a.count ≤ k := by
  constructor
  · rintro ⟨xs,s,done⟩
    obtain ⟨run,cap⟩ := execute_iff.mp done
    obtain ⟨a,got,ok,sz,_⟩ := of_execution run
    exact ⟨a,got,ok,sz.symm ▸ cap⟩
  · rintro ⟨a,got,ok,cap⟩
    obtain ⟨xs,run,sz⟩ := realize got ok
    exact ⟨xs,_,run.complete (by omega)⟩

end Footprint
end RCompress.Zstd
