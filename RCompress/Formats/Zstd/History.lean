import RCompress.Reference.Stream
import RCompress.Formats.Zstd.DecodeBlocks

/-!
At block boundaries retain only the last W+1 bytes. The extra byte
distinguishes "exactly W" from "past W" when a dictionary remains
accessible at equality under the RFC-text convention.
-/
namespace RCompress.Zstd
open LZ

variable {c : Context} {h a b pool out : Bytes} {d k : Nat}
  {qs : List Sequence} {r t : Repeats} {s u : Tracks} {block : Block} {bs : List Block}

def Related (w : Nat) (a b : Bytes) :=
  a = b ∨ (w < a.length ∧ w < b.length ∧ retain w a = retain w b)

theorem Related.symm {w : Nat} (same : Related w a b) : Related w b a := by
  rcases same with rfl | ⟨l,r,eq⟩
  · exact .inl rfl
  · exact .inr ⟨r,l,eq.symm⟩

theorem Related.append {w : Nat} (same : Related w a b) (more : Bytes) :
    Related w (a ++ more) (b ++ more) := by
  rcases same with rfl | ⟨l,r,eq⟩
  · exact .inl rfl
  refine .inr ⟨by rw [List.length_append]; omega,by rw [List.length_append]; omega,?_⟩
  rw [← retain_append,eq,retain_append]

theorem Related.access (same : Related c.window a b) (allowed : c.allowed a.length d) :
    c.allowed b.length d := by
  rcases same with rfl | ⟨l,r,_⟩
  · exact allowed
  unfold Context.allowed at *
  cases e : c.rule <;> simp only [e] at allowed ⊢ <;> split at allowed <;> split <;> omega

theorem retain_front {w : Nat} (enough : w ≤ a.length) (front : Bytes) :
    retain w (front ++ a) = retain w a := by
  rw [retain,List.length_append,show front.length + a.length - w =
    front.length + (a.length-w) by omega, ← List.drop_drop,List.drop_left]
  rfl

theorem Related.copy (same : Related c.window a b) (allowed : c.allowed a.length d)
    (ok : Copy (c.dictionary ++ a) d out) : Copy (c.dictionary ++ b) d out := by
  rcases same with rfl | ⟨l,r,eq⟩
  · exact ok
  have le : d ≤ c.window := by
    unfold Context.allowed at allowed
    cases e : c.rule <;> simp only [e] at allowed <;> split at allowed <;> omega
  rw [← copy_retain le,retain_front (Nat.le_of_lt l)] at ok
  rw [← copy_retain le,retain_front (Nat.le_of_lt r),← eq]
  exact ok

theorem Executes.transfer (run : Executes c r a pool qs out t) (same : Related c.window a b) :
    Executes c r b pool qs out t := by
  induction run generalizing b with
  | last => exact .last ..
  | @next r a f pool q qs frag rest s t size len step allowed n copy tail ih =>
    have ext := same.append f
    have allow : c.allowed (a ++ f).length s.first := by rwa [List.length_append,len]
    have access := ext.access allow
    rw [List.length_append,len] at access
    rw [List.append_assoc] at copy
    exact .next size len step access n (by rw [List.append_assoc]; exact ext.copy allow copy)
      (ih (ext.append frag))

theorem Part.transfer (run : Part c s a block out u) (same : Related c.window a b) :
    Part c s b block out u := by
  cases run with
  | raw e lim => exact .raw e lim
  | coded kind eq lit seqs exec lim => exact .coded kind eq lit seqs (exec.transfer same) lim

theorem trim_related (w : Nat) (h : Bytes) : Related w h (retain (w+1) h) := by
  by_cases le : h.length ≤ w+1
  · exact .inl (by simp [retain,Nat.sub_eq_zero_of_le le])
  · refine .inr ⟨by omega,by rw [retain_length]; omega,?_⟩
    unfold retain
    rw [List.drop_drop,List.length_drop]
    congr 1
    omega

theorem Decoded.transfer (run : Decoded c s a bs out u) (same : Related c.window a b) :
    Decoded c s b bs out u := by
  induction run generalizing b with
  | nil => exact .nil ..
  | cons one _ ih => exact .cons (one.transfer same) (ih (same.append _))

theorem trim_blocks :
    blocks c s (retain (c.window+1) h) k bs = blocks c s h k bs := by
  have test (v : Bytes × Tracks) :
      blocks c s (retain (c.window+1) h) k bs = some v ↔ blocks c s h k bs = some v := by
    obtain ⟨o,x⟩ := v
    rw [blocks_exact,blocks_exact]
    exact and_congr_left' ⟨fun e => e.transfer (trim_related ..).symm,
      fun e => e.transfer (trim_related ..)⟩
  cases l : blocks c s (retain (c.window+1) h) k bs with
  | some value => exact ((test value).mp l).symm
  | none =>
    cases eq : blocks c s h k bs with
    | none => rfl
    | some value => rw [← l]; exact (test value).mpr eq

def boundedBlocks (c : Context) (s : Tracks) (h : Bytes) (k : Nat) :
    List Block → Option (Bytes × Tracks)
  | [] => some ([],s)
  | b :: bs => do
    let (a,u) ← part c s h k b
    let (z,v) ← boundedBlocks c u (retain (c.window+1) (h ++ a)) (k-a.length) bs
    return (a ++ z,v)

theorem bounded_blocks_eq : boundedBlocks = blocks := by
  funext c s h k bs
  induction bs generalizing s h k with
  | nil => rfl
  | cons b bs ih => simp only [boundedBlocks,blocks,ih,trim_blocks]

theorem buffer_bound (run : runBuffer c r (c.dictionary ++ h).toArray h.length pool k qs =
    some (a.toArray,t)) :
    a.length ≤ c.dictionary.length + h.length + k := by
  rw [buffer_eq] at run
  obtain ⟨⟨z,_⟩,e,eq⟩ := Option.map_eq_some_iff.mp run
  have len := (execute_iff.mp e).2
  simp at eq
  obtain ⟨rfl,_⟩ := eq
  simp only [List.length_append]
  omega

end RCompress.Zstd
