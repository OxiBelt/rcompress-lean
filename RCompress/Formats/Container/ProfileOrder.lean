import RCompress.Formats.Container.DirectoryCheck
import RCompress.Formats.Container.StreamOrder

namespace RCompress.Container.Stream.ProfileOrder
open Order (Mode)

structure Status where
  mode : Mode
  seen : Bool
  deriving DecidableEq, Repr, BEq

def start : Status := ⟨.ready,false⟩

def data (e : Event) := e.data.isSome

def step (ext : Bool) (z : Status) (e : Event) : Option Status :=
  if ext || (data e && !(z.seen && e.starts)) then
    (Order.step z.mode e).map fun m => ⟨m,z.seen || e.starts⟩
  else none

def finish (z : Status) := z.seen && Order.done z.mode

def push (ext : Bool) (z : Status) (a : Located) : Option Status :=
  match event a with
  | none => some z
  | some e => step ext z e

def accepts (ext : Bool) (z : Status) (xs : List Event) : Bool :=
  ((xs.foldlM (step ext) z).map finish).getD false

def picked (ext : Bool) (k : Nat) : Bool := if ext then decide (0 < k) else decide (k = 1)

def Need (ext : Bool) (es : List Event) : Prop :=
  ValidOrder es ∧ picked ext (es.countP Event.starts) ∧ (ext = false → ∀ e ∈ es, data e)

end RCompress.Container.Stream.ProfileOrder

namespace RCompress.Container.Stream.ProfileOrder

theorem dead (xs : List Event) : Order.test none xs = false := by
  induction xs with
  | nil => rfl
  | cons e xs ih => exact ih

theorem test_cons (z : Status) (e : Event) (es : List Event) :
    Order.test (some z.mode) (e::es) = Order.test (Order.step z.mode e) es := rfl

theorem go (ext : Bool) (z : Status) (e : Event) (es : List Event) :
    accepts ext z (e::es) = true ↔ ∃ y, step ext z e = some y ∧ accepts ext y es = true := by
  rw [accepts,List.foldlM_cons,Option.bind_eq_bind]
  cases h : step ext z e with
  | none => simp
  | some y => simp [accepts]

theorem counter (ext seen starts : Bool) (n : Nat) (allowed : ext || !(seen && starts)) :
    picked ext ((seen || starts).toNat+n) = picked ext (seen.toNat+(n+if starts then 1 else 0)) := by
  cases ext <;> cases seen <;> cases starts <;> simp [picked] at allowed ⊢ <;> omega

theorem suffix (ext : Bool) (z : Status) (xs : List Event) :
    accepts ext z xs ↔ Order.test (some z.mode) xs ∧
      picked ext (z.seen.toNat+xs.countP Event.starts) ∧ (ext = false → ∀ e ∈ xs, data e) := by
  induction xs generalizing z with
  | nil =>
    rcases z with ⟨m,_|_⟩ <;> cases ext <;>
      simp [accepts,Order.test,Order.accept,picked,finish]
  | cons e es ih =>
    rw [go,test_cons,List.countP_cons,step]
    split
    next live =>
      cases h : Order.step z.mode e with
      | none => simp [dead]
      | some m =>
        have can : ext || !(z.seen && e.starts) := by cases ext <;> simp_all only [Bool.false_or,
          Bool.true_or,Bool.and_eq_true]
        have d : ext = false → data e := by
          intro off;rw [off] at live;exact (Bool.and_eq_true _ _ |>.mp live).1
        simp only [Option.map_some,Option.some.injEq,List.forall_mem_cons]
        constructor
        · rintro ⟨_,rfl,ok⟩
          have yes := (ih _).mp ok
          dsimp only at yes
          rw [counter _ _ _ _ can] at yes
          exact ⟨yes.1,yes.2.1,fun off => ⟨d off,yes.2.2 off⟩⟩
        · rintro ⟨test,seen,all⟩
          refine ⟨_,rfl,(ih _).mpr ?_⟩
          dsimp only
          rw [counter _ _ _ _ can]
          exact ⟨test,seen,fun off => (all off).2⟩
    next blocked =>
      have off : ext = false := by cases ext <;> simp_all
      subst ext
      by_cases v : data e
      · have pair : z.seen = true ∧ e.starts = true := by simpa [v] using blocked
        simp [picked,pair]
      · simp [v]

theorem exact (ext : Bool) (xs : List Event) : accepts ext start xs ↔ Need ext xs := by
  rw [suffix,Need,← Order.valid]
  simp [start]

end RCompress.Container.Stream.ProfileOrder

namespace RCompress.Container.Stream.ProfileOrder

theorem apply_events (ext : Bool) (cs : List Located) (z : Status) :
    cs.foldlM (push ext) z = (cs.filterMap event).foldlM (step ext) z := by
  induction cs generalizing z with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldlM_cons,push,List.filterMap_cons]
    cases event c with
    | none => exact ih _
    | some e =>
      dsimp only
      rw [List.foldlM_cons]
      simp only [Option.bind_eq_bind,ih]

theorem only (a : Located) : a.dataOnly ↔ ∀ e, event a = some e → data e := by
  unfold Located.dataOnly event
  cases a.chunk.value with
  | content h raw payload => obtain ⟨k,c⟩ := h;cases k <;> simp [data,Event.data]
  | _ => simp [data,Event.data]

theorem data_only (cs : List Located) :
    (∀ c ∈ cs, c.dataOnly) ↔ ∀ e ∈ cs.filterMap event, data e := by
  constructor
  · intro all e mem
    obtain ⟨a,h,eq⟩ := List.mem_filterMap.mp mem
    exact (only a).mp (all a h) e eq
  · intro all c h
    exact (only c).mpr fun e eq => all e (List.mem_filterMap.mpr ⟨c,h,eq⟩)

theorem approve (ext : Bool) (cs : List Located) :
    (∃ z, cs.foldlM (push ext) start = some z ∧ finish z) ↔
      ValidOrder (cs.filterMap event) ∧
      picked ext ((cs.filterMap event).countP Event.starts) ∧
      (ext = false → ∀ c ∈ cs, c.dataOnly) := by
  rw [data_only]
  change _ ↔ Need ext (cs.filterMap event)
  rw [← exact,accepts,apply_events]
  cases h : (cs.filterMap event).foldlM (step ext) start <;> simp

end RCompress.Container.Stream.ProfileOrder

namespace RCompress.Container.Stream.ProfileOrder

def size (ext : Bool) := if ext then 6 else 4

def key (ext : Bool) : Option Status → Nat
  | none => 0
  | some ⟨.ready,false⟩ => 1
  | some ⟨.ended,_⟩ => 2
  | some ⟨.openPart,_⟩ => 3
  | some ⟨.ready,true⟩ => if ext then 4 else 0
  | some ⟨.header,_⟩ => if ext then 5 else 0

def unpack : Nat → Option Status
  | 1 => some start
  | 2 => some ⟨.ended,true⟩
  | 3 => some ⟨.openPart,true⟩
  | 4 => some ⟨.ready,true⟩
  | 5 => some ⟨.header,false⟩
  | _ => none

def saved (ext : Bool) (xs : List Event) := xs.foldlM (step ext) start

/-- Canonicalize the two extended header states. Only a fresh
    resource can follow that header, forcing seen to true. -/
def Legal (ext : Bool) : Option Status → Bool
  | none => true
  | some ⟨.ready,s⟩ => !s || ext
  | some ⟨.header,_⟩ => ext
  | some ⟨_,s⟩ => s

theorem fits (ext : Bool) (q : Option Status) : key ext q < size ext := by
  cases ext <;> rcases q with _|⟨(_|_|_|_),_|_⟩ <;> decide

theorem legal_step (ext : Bool) (z : Status) (e : Event)
    (ok : Legal ext (some z)) : Legal ext (step ext z e) := by
  cases e
  all_goals try cases ‹Part›
  all_goals cases ext <;> rcases z with ⟨(_|_|_|_),_|_⟩ <;>
    first | rfl | exact absurd ok (by decide)

theorem legal_fold (ext : Bool) (xs : List Event) (z : Status) (ok : Legal ext (some z)) :
    Legal ext (xs.foldlM (step ext) z) := by
  induction xs generalizing z with
  | nil => exact ok
  | cons e xs ih =>
    rw [List.foldlM_cons]
    have yes := legal_step _ _ e ok
    cases h : step ext z e with
    | none => rfl
    | some u => rw [h] at yes;exact ih u yes

def resume (ext : Bool) (q : Option Status) (xs : List Event) :=
  (q.map (fun z => accepts ext z xs)).getD false

theorem headers (xs : List Event) :
    accepts true ⟨.header,true⟩ xs = accepts true ⟨.header,false⟩ xs := by
  cases xs with
  | nil => rfl
  | cons e xs =>
    cases e
    all_goals try cases ‹Part›
    all_goals rfl

theorem restore (ext : Bool) (q : Option Status) (xs : List Event) (ok : Legal ext q) :
    resume ext (unpack (key ext q)) xs = resume ext q xs := by
  cases ext <;> rcases q with _|⟨(_|_|_|_),_|_⟩ <;>
    first | rfl | exact (headers xs).symm | exact absurd ok (by decide)

theorem reach (ext : Bool) (xs : List Event) : Legal ext (saved ext xs) :=
  legal_fold ext xs start (by cases ext <;> rfl)

theorem append (ext : Bool) (a b : List Event) :
    Need ext (a++b) ↔ resume ext (saved ext a) b := by
  rw [← exact,accepts,List.foldlM_append,Option.bind_eq_bind]
  unfold saved
  cases a.foldlM (step ext) start <;> rfl

end RCompress.Container.Stream.ProfileOrder

namespace RCompress.Container.Stream.ProfileOrder

def exampleOf (i : Nat) : List Event :=
  match i with
  | 0 => [.after]
  | 1 => []
  | 2 => [.part .whole]
  | 3 => [.part .first]
  | 4 => [.part .whole,.other]
  | _ => [.before]

def probes : List (List Event) :=
  [[],[.after],[.part .whole],[.part .last],[.other,.part .whole]]

def observations (ext : Bool) (a : List Event) :=
  probes.map fun r => resume ext (saved ext a) r

theorem reachable (ext : Bool) : ∀ i : Fin (size ext),
    key ext (saved ext (exampleOf i.val)) = i.val := by
  cases ext <;> decide +kernel

theorem separate (ext : Bool) : ∀ i j : Fin (size ext),
    observations ext (exampleOf i.val) = observations ext (exampleOf j.val) → i = j := by
  cases ext <;> decide +kernel

end RCompress.Container.Stream.ProfileOrder

namespace RCompress.Container.Stream.ProfileOrder

def Sufficient (ext : Bool) (k : Nat) :=
  ∃ encode : List Event → Nat, (∀ a, encode a < k) ∧
    ∀ a b, encode a = encode b → ∀ tail, Need ext (a++tail) ↔ Need ext (b++tail)

theorem minimum (ext : Bool) (k : Nat) : Sufficient ext k ↔ size ext ≤ k := by
  constructor
  · rintro ⟨encode,small,law⟩
    let ids := Numbering.numbers (size ext) (by cases ext <;> decide)
    refine ids.minimum (fun i => encode (exampleOf i.val)) ?_ _ (fun _ => small _)
    intro i j eq
    apply separate
    apply List.map_congr_left
    intro tail _
    have yes := law _ _ eq tail
    rw [append,append] at yes
    exact Bool.eq_iff_iff.mpr yes
  · intro enough
    refine ⟨fun a => key ext (saved ext a),fun _ => Nat.lt_of_lt_of_le (fits ..) enough,?_⟩
    intro a b eq tail
    dsimp only at eq
    rw [append,append,← restore ext _ tail (reach ext a),← restore ext _ tail (reach ext b),eq]

theorem widths (ext : Bool) (w : Nat) :
    Sufficient ext (2^w) ↔ (if ext then 3 else 2) ≤ w := by
  rw [minimum]
  constructor
  · intro fitsAll
    by_cases small : w < (if ext then 3 else 2)
    · cases ext
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ 1 by simp at small;omega)
        simp [size] at fitsAll
        omega
      · have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ 2 by simp at small;omega)
        simp [size] at fitsAll
        omega
    · omega
  · intro le
    exact Nat.le_trans (by cases ext <;> decide) (Nat.pow_le_pow_right (by decide) le)

end RCompress.Container.Stream.ProfileOrder

namespace RCompress.Container.Stream.ProfileOrder

abbrev Code (ext : Bool) := BitVec (if ext then 3 else 2)

def encode (ext : Bool) (q : Option Status) : Code ext := BitVec.ofNat _ (key ext q)

def next (ext : Bool) (x : Code ext) (e : Event) : Code ext :=
  encode ext ((unpack x.toNat).bind (fun z => step ext z e))

def locateStep (ext : Bool) (x : Code ext) (a : Located) : Code ext :=
  match event a with
  | none => x
  | some e => next ext x e

def close (ext : Bool) (x : Code ext) := ((unpack x.toNat).map finish).getD false

def initial (ext : Bool) := encode ext (some start)

end RCompress.Container.Stream.ProfileOrder

namespace RCompress.Container.Stream.ProfileOrder

theorem packed (ext : Bool) (q : Option Status) : (encode ext q).toNat = key ext q := by
  rw [encode,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
    (Nat.lt_of_lt_of_le (fits ext q) (by cases ext <;> decide))]

theorem update (ext : Bool) (q : Option Status) (ok : Legal ext q) (e : Event) :
    next ext (encode ext q) e = encode ext (q.bind (fun z => step ext z e)) := by
  rw [next,packed]
  cases ext <;> rcases q with _|⟨(_|_|_|_),_|_⟩
  all_goals first | rfl | exact absurd ok (by decide) | skip
  all_goals cases e
  all_goals try cases ‹Part›
  all_goals rfl

theorem folded (ext : Bool) (xs : List Event) (z : Status) (ok : Legal ext (some z)) :
    xs.foldl (next ext) (encode ext (some z)) = encode ext (xs.foldlM (step ext) z) := by
  induction xs generalizing z with
  | nil => rfl
  | cons e xs ih =>
    rw [List.foldl_cons,update ext _ ok,List.foldlM_cons,Option.bind_some]
    have good := legal_step ext z e ok
    cases h : step ext z e with
    | none =>
      change xs.foldl (next ext) (encode ext none) = encode ext none
      clear good h ih
      induction xs with
      | nil => rfl
      | cons b bs more => rw [List.foldl_cons,update ext none rfl];exact more
    | some t => rw [h] at good;exact ih _ good

theorem itinerary (ext : Bool) (cs : List Located) (x : Code ext) :
    cs.foldl (locateStep ext) x = (cs.filterMap event).foldl (next ext) x := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons,locateStep,List.filterMap_cons]
    cases event c <;> exact ih _

theorem exact_code (ext : Bool) (cs : List Located) :
    close ext (cs.foldl (locateStep ext) (initial ext)) ↔ Need ext (cs.filterMap event) := by
  rw [itinerary,initial,folded _ _ _ (by cases ext <;> rfl),close,packed]
  rw [← List.append_nil (cs.filterMap event),append,List.append_nil]
  rw [← restore _ _ [] (reach ext _)]
  rfl

end RCompress.Container.Stream.ProfileOrder

namespace RCompress.Container.Stream.ProfileOrder.Trials

def reference (ext : Bool) (es : List Event) :=
  match scan false .other 0 es with
  | some n => picked ext n && (ext || es.all data)
  | none => false

def coverage (ext : Bool) (es : List Event) :=
  let code := es.foldl (next ext) (initial ext)
  let seen := saved ext es
  let answer := reference ext es
  code.toNat == key ext seen && close ext code == answer &&
    accepts ext start es == answer &&
    probes.all (fun tail => resume ext (unpack code.toNat) tail == reference ext (es++tail))

end RCompress.Container.Stream.ProfileOrder.Trials
