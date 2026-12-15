import RCompress.Formats.Container.TileCutMinimum

namespace RCompress.Container.Tiles.Cut

open Aggregate Register

/-- Reconstruct the live lanes for the mixed index without materializing the tile word. -/
def reload (build : Nat → Counts) (i : Nat) : Register.Live :=
  if i < 4 then ⟨i,0,seed i⟩
  else
    let j := Predict.start i
    let z := build j
    let a := (origin j z).toNat
    let b := a+z.d.toNat
    if i < b then ⟨j,BitVec.ofNat 64 (i-a),z⟩
    else ⟨j+1,BitVec.ofNat 64 (i-b),shift j z⟩

theorem rebuild {build : Nat → Counts} (good : Lookup.Good build) {i n : Nat}
    (le : n ≤ 103) (lo : offset n ≤ i) (hi : i < offset (n+1)) :
    reload build i = ⟨n,BitVec.ofNat 64 (i-offset n),seed n⟩ := by
  have upper := mono (n := n+1) (m := 104) (by omega)
  have lim : offset 104 = 36451839895095363876 := by decide +kernel
  have bound : i < 36451839895095363876 := by omega
  have eq := Predict.unique (by omega) lo hi
  rw [reload]
  split
  next tiny =>
    rw [Predict.locate,ite_eq_left tiny] at eq
    subst n
    have first : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases first with rfl|rfl|rfl|rfl <;> rfl
  next large =>
    have big : 4 ≤ i := by omega
    have cap := (Predict.close big (by omega)).2.2
    rw [Predict.locate,ite_eq_right large] at eq
    dsimp only at eq ⊢
    rw [good i big bound,Lookup.origin_exact cap,direct cap,
      show offset (Predict.start i)+count (Predict.start i) = offset (Predict.start i+1) from rfl]
    rw [← eq]
    split <;> rfl

theorem reload_ok {build : Nat → Counts} (good : Lookup.Good build) {ts : Word} {z : Register.Live}
    (saved : Register.save ts = some z) : reload build (Aggregate.finish z).toNat = z := by
  obtain ⟨eq,le,id,_⟩ := output saved
  have count_eq : z.counts = seed z.extent := by
    rw [window,← show Register.pack (lag z.extent) = z.counts from by
      rw [Register.fits] at saved
      split at saved
      · cases saved;rfl
      · contradiction]
  obtain ⟨lo,hi⟩ := bounds ts
  rw [exact_finish saved,rebuild good (by omega) lo hi,Aggregate.save,Nat.add_sub_cancel_left,
    ← eq,← id,← count_eq]
  simp

end RCompress.Container.Tiles.Cut

namespace RCompress.Container.Tiles.Cut
open Aggregate RCompress.Container.Tiles.Packets

abbrev Code := BitVec 66

def freeze : Option State → Code
  | none => 0
  | some st => BitVec.ofNat 66 (serial st+1)

def boundary : Nat := 36451839895095363876
def partials : Nat := 6419189577832089892

theorem count_eq : offset 104 = boundary ∧ offset 100 = partials := by decide +kernel

def reopen (build : Nat → Register.Counts) (c : Convention) (key : Code) : Option State :=
  let i := key.toNat
  if i = 0 then none
  else if i < 10 then some (enter ((initial c []).drop (i-1)))
  else
    let r := i-10
    if r < boundary then some (.stream (reload build r) .ready)
    else if r < boundary+partials then some (.stream (reload build (r-boundary)) .tag)
    else if r < boundary+2*partials then some (.stream (reload build (r-(boundary+partials))) .kind)
    else if r < boundary+3*partials then some (.stream (reload build (r-(boundary+2*partials))) .flag)
    else none

theorem no_wrap {c : Convention} {xs : Bytes} {x : State} (hit : consume c xs = some x) :
    (freeze (some x)).toNat = serial x+1 := by
  have h := (represents hit).1
  rw [population] at h
  rw [freeze,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem header_ok {c : Convention} {xs : Bytes} {b : UInt8} {tail : Bytes}
    (hit : consume c xs = some (.header b tail)) (build : Nat → Register.Counts) :
    reopen build c (freeze (some (.header b tail))) = some (.header b tail) := by
  have eq := sound hit
  change xs ++ b::tail = initial c [] at eq
  have sz := congrArg List.length eq
  rw [List.length_append,List.length_cons,equal_length,span] at sz
  rw [reopen,no_wrap hit,serial]
  dsimp only
  rw [ite_eq_right (by omega),ite_eq_left (by omega),← eq,
    show 8-tail.length+1-1 = xs.length by omega,List.drop_left]
  rfl

theorem stream_ok {c : Convention} {xs : Bytes} {z : Register.Live} {p : Phase}
    {build : Nat → Register.Counts} (good : Lookup.Good build)
    (hit : consume c xs = some (.stream z p)) :
    reopen build c (freeze (some (.stream z p))) = some (.stream z p) := by
  obtain ⟨ts,saved,_,limit⟩ := sound hit
  obtain ⟨eq,cap,_⟩ := Register.output saved
  have full : (Aggregate.finish z).toNat < boundary := by
    rw [← count_eq.1,exact_finish saved]
    exact Nat.lt_of_lt_of_le (bounds ts).2 (mono (by omega))
  have early : p = .ready ∨ (Aggregate.finish z).toNat < partials := by
    rcases limit with yes|no
    · exact .inl yes
    right
    rw [← count_eq.2,exact_finish saved]
    exact Nat.lt_of_lt_of_le (bounds ts).2 (mono (by omega))
  rw [reopen,no_wrap hit]
  have restore := reload_ok good saved
  have close (phase : Phase) (i : Nat) (eq : i = (Aggregate.finish z).toNat) :
      some (State.stream (reload build i) phase) = some (.stream z phase) := by rw [eq,restore]
  unfold boundary partials at *
  generalize key : (Aggregate.finish z).toNat = n at full early restore close
  cases p <;> simp at early <;> simp only [serial,pending,count_eq.1,count_eq.2,boundary,partials,key]
  all_goals
    split <;> try omega
    split <;> try omega
    repeat' first | split | (apply close;omega) | omega

end RCompress.Container.Tiles.Cut

namespace RCompress.Container.Tiles.Cut
open Aggregate RCompress.Container.Tiles.Packets

variable {build : Nat → Register.Counts}

theorem resume_eq (good : Lookup.Good build) (c : Convention) (xs : Bytes) :
    reopen build c (freeze (consume c xs)) = consume c xs := by
  cases h : consume c xs with
  | none => rfl
  | some st =>
    cases st with
    | header => exact header_ok h _
    | stream => exact stream_ok good h

def push (build : Nat → Register.Counts) (c : Convention) (key : Code) (xs : Bytes) :=
  freeze ((reopen build c key).bind (fun st => feed st xs))

def endCode (build : Nat → Register.Counts) (c : Convention) (key : Code) :=
  (reopen build c key).bind Packets.finish

theorem advance (good : Lookup.Good build) (c : Convention) (xs ys : Bytes) :
    push build c (freeze (consume c xs)) ys = freeze (consume c (xs++ys)) := by
  rw [push,resume_eq good]
  simp only [consume,List.foldlM_append,Option.bind_eq_bind,feed]

theorem loop (good : Lookup.Good build) (c : Convention) (ps : List Bytes) (xs : Bytes) :
    ps.foldl (push build c) (freeze (consume c xs)) =
      freeze (consume c (xs++ps.flatten)) := by
  induction ps generalizing xs with
  | nil => simp
  | cons chunk rest ih =>
    rw [List.foldl_cons,advance good,ih,List.flatten_cons,List.append_assoc]

def process (build : Nat → Register.Counts) (c : Convention) (ps : List Bytes) :=
  endCode build c (ps.foldl (push build c) (freeze (some (Packets.start c))))

theorem correct (good : Lookup.Good build) (c : Convention) (ps : List Bytes) :
    process build c ps = Aggregate.encode c ps.flatten := by
  have whole := loop good c ps []
  rw [List.nil_append] at whole
  change endCode _ _ (ps.foldl (push build c) (freeze (consume c []))) = _
  rw [whole,endCode,resume_eq good,← Packets.exact]
  rfl

theorem cached (b f : Nat) (c : Convention) (ps : List Bytes) :
    process (Anchors.lookup b f (Anchors.materialize b f)) c ps = Aggregate.encode c ps.flatten :=
  correct (Anchors.provider b f) c ps

theorem invalid (build : Nat → Register.Counts) (c : Convention) (key : Code) :
    reopen build c key = none ↔ key.toNat = 0 ∨ 55709408628591633562 ≤ key.toNat := by
  simp only [reopen]
  generalize key.toNat = n
  have a : boundary = 36451839895095363876 := rfl
  have b : partials = 6419189577832089892 := rfl
  split
  · simp_all
  split
  · simp;omega
  split
  · simp;omega
  split
  · simp;omega
  split
  · simp;omega
  split <;> simp <;> omega

end RCompress.Container.Tiles.Cut
