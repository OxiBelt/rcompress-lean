import RCompress.Formats.Deflate.FieldsStage

namespace RCompress.Deflate.Live
open Wire RCompress.Deflate.Dynamic

structure Growth where
  info : Metadata
  book : Alphabet
  cached : book = info.alphabet
  left : Nat
  rev : List Nat

namespace Growth

def start (m : Metadata) : Growth := ⟨m,m.alphabet,rfl,m.literals+m.distances,[]⟩

def previous (s : Growth) := s.rev.head?

def add (s : Growth) (r : Run) : Growth :=
  {s with left := s.left - r.count,
          rev := List.replicate r.count (r.value s.previous) ++ s.rev}

def build (rule : Rule) (s : Growth) := make rule s.info.literals s.rev.reverse

structure Fits (rule : Rule) (s : Growth) : Prop where
  valid : s.info.valid rule
  size : s.rev.length+s.left = s.info.literals+s.info.distances
  widths : ∀ w ∈ s.rev, w ≤ 15

/-- The remaining width commands encode one suffix of the joint vector. -/
def Rest (rule : Rule) (s : Growth) (b : Books) (bs : Bits) :=
  ∃ ws, ws.length = s.left ∧ Widths s.book s.previous ws bs ∧
    make rule s.info.literals (s.rev.reverse++ws) = some b

variable {rule : Rule} {s : Growth} {b : Books} {r : Run} {bs : Bits} {m : Metadata}

theorem initial (ok : m.valid rule) :
    Fits rule (start m) ∧ 0 < (start m).left := by
  refine ⟨⟨ok,by simp [start],by simp [start]⟩,?_⟩
  unfold Metadata.valid at ok
  simp only [start];omega

theorem bounded (ok : Fits rule s) :
    s.info.fields.length ≤ 19 ∧ s.rev.length+s.left ≤ 318 := by
  have := ok.valid
  unfold Metadata.valid at this
  rw [ok.size];omega

theorem value_bound (ok : Fits rule s) (r : Run) : r.value s.previous ≤ 15 := by
  rw [Run.value]
  split
  · omega
  split
  · cases h : s.previous with
    | none => exact Nat.zero_le _
    | some v => exact ok.widths _ (List.mem_of_mem_head? h)
  · omega

theorem bounded_add (ok : Fits rule s) (le : r.count ≤ s.left) : Fits rule (s.add r) := by
  refine ⟨ok.valid,?_,?_⟩
  · have := ok.size
    simp only [add,List.length_append,List.length_replicate];omega
  · intro w mem
    rcases List.mem_append.mp mem with copies | old
    · have eq := (List.mem_replicate.mp copies).2
      rw [eq];exact value_bound ok _
    · exact ok.widths _ old

theorem previous_add (s : Growth) (r : Run) :
    (s.add r).previous = some (r.value s.previous) := by
  have pos := Run.positive r
  simp [previous,add,List.head?_append,List.head?_replicate,show r.count ≠ 0 by omega]

theorem reverse_add (s : Growth) (r : Run) :
    (s.add r).rev.reverse = s.rev.reverse ++ List.replicate r.count (r.value s.previous) := by
  simp [add]

theorem event_size (ok : r.Valid s.book s.previous) :
    0 < (r.bits s.book).length ∧ (r.bits s.book).length ≤ 14 := by
  rw [s.cached] at ok ⊢
  exact command_size ok

theorem empty_iff (done : s.left = 0) :
    Rest rule s b bs ↔ bs = [] ∧ build rule s = some b := by
  constructor
  · rintro ⟨ws,size,path,eq⟩
    cases path with
    | done => exact ⟨rfl,by simpa [build] using eq⟩
    | step first =>
      obtain ⟨r,_,_,e,_⟩ := RunSpec.fields first
      have := r.positive
      rw [List.length_append,List.length_replicate] at size;omega
  · rintro ⟨rfl,hit⟩
    exact ⟨[],done.symm,.done _,by simpa [build] using hit⟩

theorem extend (ok : r.Valid s.book s.previous) (le : r.count ≤ s.left)
    (rem : Rest rule (s.add r) b bs) :
    Rest rule s b (r.bits s.book ++ bs) := by
  obtain ⟨ws,sz,tail,got⟩ := rem
  rw [previous_add] at tail
  rw [reverse_add,List.append_assoc] at got
  refine ⟨_,?_,.step (Run.spec ok) tail,got⟩
  rw [List.length_append,List.length_replicate,sz]
  simp only [add];omega

theorem peel (pos : 0 < s.left) (rem : Rest rule s b bs) :
    ∃ r : Run, ∃ tail, r.Valid s.book s.previous ∧ r.count ≤ s.left ∧
      bs = r.bits s.book ++ tail ∧ Rest rule (s.add r) b tail := by
  obtain ⟨ws,sz,path,got⟩ := rem
  cases path with
  | done => simp at sz;omega
  | @step prev w n xs code rest first later =>
    obtain ⟨r,ok,rfl,rfl,rfl⟩ := RunSpec.fields first
    rw [List.length_append,List.length_replicate] at sz
    refine ⟨r,rest,ok,by omega,rfl,xs,?_,?_,?_⟩
    · simp only [add];omega
    · rw [previous_add];exact later
    · rw [reverse_add,List.append_assoc];exact got

end Growth
end RCompress.Deflate.Live
