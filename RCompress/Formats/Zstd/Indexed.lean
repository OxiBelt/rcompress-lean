import RCompress.Algorithms.Indexed
import RCompress.Formats.Zstd.Sequences

namespace RCompress.Zstd
open LZ

/-- Keep dictionary and previous bytes once at the front of the buffer.
    The logical stream position excludes the dictionary. -/
def runBuffer (c : Context) (r : Repeats) (buf : Buffer) (written : Nat)
    (pool : Bytes) (limit : Nat) : List Sequence → Option (Buffer × Repeats)
  | [] => if pool.length ≤ limit then some (buf ++ pool.toArray,r) else none
  | q :: qs => do
    let s ← resolve r q.literals q.offset
    let front := pool.take q.literals
    let used := q.literals + q.length
    if sized q ∧ front.length = q.literals ∧ c.allowed (written+q.literals) s.first ∧
        0 < s.first ∧ s.first ≤ buf.size+front.length ∧ used ≤ limit then
      let next := appendCopy (buf ++ front.toArray) s.first q.length
      runBuffer c s next (written+used) (pool.drop q.literals) (limit-used) qs
    else none

theorem append_array (a b : Bytes) : a.toArray ++ b.toArray = (a ++ b).toArray := by
  rw [← Array.toList_inj]
  simp

theorem buffer_eq (c : Context) (r : Repeats) (h pool : Bytes) (k : Nat) (qs : List Sequence) :
    runBuffer c r (c.dictionary ++ h).toArray h.length pool k qs =
    (execute c r h pool k qs).map fun (xs,t) => ((c.dictionary ++ h ++ xs).toArray,t) := by
  induction qs generalizing r h pool k with
  | nil =>
    rw [execute,runBuffer]
    split <;> simp
  | cons q qs ih =>
    rw [execute,runBuffer]
    cases e : resolve r q.literals q.offset with
    | none => rfl
    | some s =>
      simp only [Option.bind_eq_bind,Option.bind_some,List.size_toArray,List.length_append]
      split
      next guard =>
        obtain ⟨_,len,_,pos,avail,_⟩ := guard
        let a := pool.take q.literals
        let history := c.dictionary ++ h ++ a
        let copy := periodic history s.first q.length
        have enough : s.first ≤ history.length := by
          simp only [history,List.length_append,a]
          exact avail
        have size : h.length + (q.literals+q.length) = (h ++ a ++ copy).length := by
          simp [copy,a,len]
        have buf := appendCopy_periodic history pos enough q.length
        rw [append_array,buf,size,show history ++ copy = c.dictionary ++ (h ++ a ++ copy)
          by simp [history],ih]
        cases run : execute c s (h ++ a ++ copy) (pool.drop q.literals)
            (k-(q.literals+q.length)) qs <;> simp [copy,history,a,List.append_assoc] at *
      next => rfl

def executeIndexed (c : Context) (r : Repeats) (h pool : Bytes) (k : Nat)
    (qs : List Sequence) : Option (Bytes × Repeats) :=
  let buf := (c.dictionary ++ h).toArray
  let start := buf.size
  (runBuffer c r buf h.length pool k qs).map fun (out,s) => (out.toList.drop start,s)

theorem indexed_eq : executeIndexed = execute := by
  funext c r h pool k qs
  simp only [executeIndexed,buffer_eq]
  cases run : execute c r h pool k qs with
  | none => rfl
  | some res =>
    obtain ⟨out,state⟩ := res
    simp only [Option.map_some,List.size_toArray,List.drop_left]

end RCompress.Zstd
