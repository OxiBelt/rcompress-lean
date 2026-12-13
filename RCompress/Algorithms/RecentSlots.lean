import RCompress.Spec.Spelling

namespace RCompress.Brotli.Encode.Cache

/-- Changes between four adjacent run positions, newest first in
    the high bit. A zero bit duplicates the previous run. -/
abbrev Slot := Fin 8

def view (r : Recent) (i : Slot) : Recent :=
  let a := r.last
  let b := r.second
  let c := r.third
  match i.val with
  | 0 => ⟨a,a,a,a⟩
  | 1 => ⟨a,a,a,b⟩
  | 2 => ⟨a,a,b,b⟩
  | 3 => ⟨a,a,b,c⟩
  | 4 => ⟨a,b,b,b⟩
  | 5 => ⟨a,b,b,c⟩
  | 6 => ⟨a,b,c,c⟩
  | _ => r

def move (r : Recent) (d : Nat) :=
  if d = r.last then r else Recent.mk d r.last r.second r.third

def push (r : Recent) (d : Nat) (i : Slot) : Slot :=
  ⟨(if d = r.last then 0 else 4) + i.val/2,by split <;> omega⟩

def shift (r : Recent) (d tag : Nat) (i : Slot) :=
  if tag = 0 then i else push r d i

def follow (r : Recent) : Phrase → Recent
  | .tail _ => r
  | .back _ d _ => move r d

def endpoint (r : Recent) (ps : List Phrase) := ps.foldl follow r

theorem cases8 (i : Slot) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨
    i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by revert i;decide +kernel

theorem first (r : Recent) (i : Slot) : (view r i).last = r.last := by
  rcases cases8 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem start (r : Recent) : view r 7 = r := rfl

theorem shifted (r : Recent) (d : Nat) (i : Slot) :
    (Recent.mk d (view r i).last (view r i).second (view r i).third) =
      view (move r d) (push r d i) := by
  by_cases same : d = r.last
  · subst d
    simp only [move,push,↓reduceIte]
    rcases cases8 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · simp only [move,push,same,↓reduceIte]
    rcases cases8 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

variable {p : Distances} {r t b : Recent} {i : Slot} {d : Nat} {index : Index}
  {q : Packet} {part : Phrase} {ps : List Phrase} {qs : List Packet}

theorem record (ok : index.Valid p (view b i) d) :
    (view b i).record index.code d = view (move b d) (shift b d index.code i) := by
  rw [Recent.record,shift]
  split
  next zero =>
    have short := (Index.short ok (by omega)).2.2
    rw [zero] at short
    have same : b.last = d := (first b i).symm.trans short
    rw [move,ite_eq_left same.symm]
  next => exact shifted b d i

theorem local_state (ok : Spells p r part q t) (eq : r = view b i) :
    ∃ next, t = view (follow b part) next := by
  subst r
  cases ok with
  | tail => exact ⟨i,rfl⟩
  | back _ valid _ => exact ⟨_,record valid⟩

theorem state (sched : Schedule p r ps qs t) (eq : r = view b i) :
    ∃ next, t = view (endpoint b ps) next := by
  induction sched generalizing b i with
  | nil => exact ⟨_,eq⟩
  | cons one more ih =>
    obtain ⟨_,seen⟩ := local_state one eq
    exact ih seen

def possible (b : Recent) (ps : List Phrase) :=
  (List.finRange 8).map (view (endpoint b ps))

theorem covers (sched : Schedule p r ps qs t) : t ∈ possible r ps := by
  obtain ⟨i,found⟩ := state (b := r) (i := 7) sched rfl
  exact List.mem_map.mpr ⟨i,List.mem_finRange _,found.symm⟩

theorem width (b : Recent) (ps : List Phrase) : (possible b ps).length = 8 := by
  simp [possible]

end RCompress.Brotli.Encode.Cache
