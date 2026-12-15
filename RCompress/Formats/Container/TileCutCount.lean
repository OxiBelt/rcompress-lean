import RCompress.Formats.Container.TilePackets

namespace RCompress.Container.Tiles.Cut

open Aggregate RCompress.Container.Tiles.Packets

/-- Partial introduction, complete tile boundary or one of three proper tile prefixes. -/
abbrev Point := Fin 9 ⊕ (Family 103 ⊕ (Family 99 × Fin 3))

def catalogue : Numbering Point :=
  (Numbering.numbers 9 (by decide)).choice
    ((numbers 103).choice ((numbers 99).pair (Numbering.numbers 3 (by decide))))

theorem population : catalogue.count = 55709408628591633561 := by decide +kernel

def phase (i : Fin 3) :=
  if i.val = 0 then Phase.tag else if i.val = 1 then Phase.kind else Phase.flag

def bytes (c : Convention) : Point → Bytes
  | .inl i => (initial c []).take i.val
  | .inr (.inl x) => initial c x.val
  | .inr (.inr (x,i)) => initial c x.val ++ (phase i).bytes

def machine (c : Convention) : Point → State
  | .inl i => enter ((initial c []).drop i.val)
  | .inr (.inl x) => .stream (Register.expected x.val.reverse) .ready
  | .inr (.inr (x,i)) => .stream (Register.expected x.val.reverse) (phase i)

theorem header (xs ys : Bytes) :
    xs.foldlM step (enter (xs++ys)) = some (enter ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,List.foldlM_cons,enter,step,ite_eq_left rfl]
    exact ih

theorem partial_step {z : Register.Live} (size : z.extent ≤ 99) (i : Fin 3) :
    (phase i).bytes.foldlM step (.stream z .ready) = some (.stream z (phase i)) := by
  have yes : z.extent+4 ≤ 103 := by omega
  unfold phase
  split
  · simp [Phase.bytes,step,yes]
  next => split <;> simp [Phase.bytes,step,yes]

theorem image (c : Convention) (q : Point) : consume c (bytes c q) = some (machine c q) := by
  rcases q with i|(x|⟨x,i⟩)
  · have h := header ((initial c []).take i.val) ((initial c []).drop i.val)
    rw [List.take_append_drop] at h
    exact h
  · exact recognized c (by rw [Register.fits,ite_eq_left x.property])
  · have le := x.property
    have live : Register.save x.val = some (Register.expected x.val.reverse) := by
      rw [Register.fits,ite_eq_left (by omega)]
    have ok := recognized c live
    rw [consume] at ok
    rw [bytes,consume,List.foldlM_append,ok]
    have h := (Register.output live).1
    exact partial_step (z := Register.expected x.val.reverse) (by omega) i

end RCompress.Container.Tiles.Cut

namespace RCompress.Container.Tiles.Cut
open Aggregate RCompress.Container.Tiles.Packets

def pending (s : Register.Live) (j : Nat) :=
  9 + (offset 104 + ((Aggregate.finish s).toNat + offset 100*j))

def serial : State → Nat
  | .header _ rest => 8-rest.length
  | .stream s .ready => 9 + (Aggregate.finish s).toNat
  | .stream s .tag => pending s 0
  | .stream s .kind => pending s 1
  | .stream s .flag => pending s 2

theorem partial_code (s : Register.Live) (i : Fin 3) :
    serial (.stream s (phase i)) = pending s i.val := by
  rcases i with ⟨_|⟨_|⟨_|i⟩⟩,h⟩
  · rfl
  · rfl
  · rfl
  · omega

theorem numbered (c : Convention) (q : Point) : serial (machine c q) = catalogue.rank q := by
  rcases q with i|(x|⟨x,i⟩)
  · have h : ((initial c []).drop i.val).length = 9-i.val := by
      simp [equal_length,span]
    change serial (enter ((initial c []).drop i.val)) = i.val
    generalize (initial c []).drop i.val = rest at *
    cases rest with
    | nil => rw [List.length_nil] at h;omega
    | cons x rest =>
      rw [enter,serial]
      rw [List.length_cons] at h;omega
  · have hit : Register.save x.val = some (Register.expected x.val.reverse) := by
      rw [Register.fits,ite_eq_left x.property]
    rw [machine,serial,exact_finish hit]
    rfl
  · have le := x.property
    have hit : Register.save x.val = some (Register.expected x.val.reverse) := by
      rw [Register.fits,ite_eq_left (by omega)]
    rw [machine,partial_code,pending,exact_finish hit]
    rfl

theorem injective {c : Convention} {a b : Point} (same : bytes c a = bytes c b) : a = b := by
  have eq := image c a
  rw [same,image] at eq
  have id := congrArg serial (Option.some.inj eq)
  rw [numbered,numbered] at id
  rw [← catalogue.decode a,← id,catalogue.decode]

end RCompress.Container.Tiles.Cut

namespace RCompress.Container.Tiles.Cut
open Aggregate RCompress.Container.Tiles.Packets

theorem cover {c : Convention} {xs : Bytes} {st : State} (ok : consume c xs = some st) :
    ∃ q, bytes c q = xs := by
  have valid := sound ok
  cases st with
  | header x rest =>
    change xs ++ x::rest = initial c [] at valid
    have size := congrArg List.length valid
    rw [List.length_append,List.length_cons,equal_length,span] at size
    refine ⟨.inl ⟨xs.length,by omega⟩,?_⟩
    rw [bytes,← valid,List.take_left]
  | stream z p =>
    obtain ⟨ts,found,rfl,cap⟩ := valid
    obtain ⟨size,le,_⟩ := Register.output found
    cases p with
    | ready => exact ⟨.inr (.inl ⟨ts,by omega⟩),by simp [bytes,Phase.bytes]⟩
    | tag =>
      simp at cap
      exact ⟨.inr (.inr (⟨ts,by omega⟩,0)),rfl⟩
    | kind =>
      simp at cap
      exact ⟨.inr (.inr (⟨ts,by omega⟩,1)),rfl⟩
    | flag =>
      simp at cap
      exact ⟨.inr (.inr (⟨ts,by omega⟩,2)),rfl⟩

theorem represents {c : Convention} {xs : Bytes} {st : State} (ok : consume c xs = some st) :
    serial st < catalogue.count ∧ machine c (catalogue.unrank (serial st)) = st := by
  obtain ⟨q,rfl⟩ := cover ok
  rw [image] at ok
  cases ok
  rw [numbered,catalogue.decode]
  exact ⟨catalogue.bound _,rfl⟩

end RCompress.Container.Tiles.Cut
