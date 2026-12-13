import RCompress.Algorithms.OnlineSchedule
import RCompress.Algorithms.Freeze

namespace RCompress.Brotli.Encode.Late
open Wire Optimal

def cmdIds := [0,129,256]
def distIds := [0,2,17]

def activePacket (q : Packet) :=
  cmdIds.contains q.tag && q.distance.all (fun i => distIds.contains i.code)

def enabled (r : Recent) (q : Phrase) := (options {} r q).filter activePacket

def first := Phrase.back (List.replicate 13 65) 4 2
def middle := Phrase.back [] 4 2
def last (push : Bool) := Phrase.back [] (if push then 11 else 15) 3
def body (push : Bool) (k : Nat) := List.replicate k middle ++ [last push]
def program (push : Bool) (k : Nat) := first :: body push k

def keep := ordinaryPacket (List.replicate 13 65) 2 ⟨0,0⟩
def move := ordinaryPacket (List.replicate 13 65) 2 ⟨17,1⟩
def silence := repeatPacket [] 2
def final := ordinaryPacket [] 3 ⟨2,0⟩

def prior (push : Bool) := if push then Recent.mk 4 4 11 15 else {}
def opening (push : Bool) := if push then move else keep
def later (k : Nat) := List.replicate k silence ++ [final]
def schedule (push : Bool) (k : Nat) := opening push :: later k

def admissible (r : Recent) (ps : List Phrase) (qs : List Packet) :=
  (∃ t, Schedule (Config.params {}) r ps qs t) ∧ ∀ q ∈ qs, activePacket q

theorem front : enabled {} first = [keep,move] := by decide +kernel

theorem rest (b : Bool) : enabled (prior b) middle = [silence] := by
  cases b <;> decide +kernel

theorem suffix (a b : Bool) : enabled (prior a) (last b) = if a = b then [final] else [] := by
  cases a <;> cases b <;> decide +kernel

theorem separate {r : Recent} {q : Packet} {xs : Bytes} {d n : Nat} {ps qs}
    (valid : Feasible 16 (.back xs d n)) :
    admissible r (.back xs d n :: ps) (q::qs) ↔
      q ∈ enabled r (.back xs d n) ∧ admissible (following r (.back xs d n) q) ps qs := by
  have width : legal 16 := ⟨by decide,by decide⟩
  constructor
  · rintro ⟨⟨t,sched⟩,on⟩
    obtain ⟨covered,tail⟩ := List.forall_mem_cons.mp on
    cases sched with
    | cons first later =>
      rw [Spells.finish first] at later
      have eq := Spells.finish first
      rw [eq] at first
      exact ⟨List.mem_filter.mpr ⟨(copy_exact width valid).mpr first,covered⟩,⟨_,later⟩,tail⟩
  · rintro ⟨one,⟨t,steps⟩,covered⟩
    obtain ⟨hit,on⟩ := List.mem_filter.mp one
    exact ⟨⟨t,.cons ((copy_exact width valid).mp hit) steps⟩,
      List.forall_mem_cons.mpr ⟨on,covered⟩⟩

theorem step {r : Recent} {xs : Bytes} {d n : Nat} {ps qs}
    (valid : Feasible 16 (.back xs d n)) :
    admissible r (.back xs d n :: ps) qs ↔
      ∃ q ∈ enabled r (.back xs d n), ∃ tail, qs = q::tail ∧
        admissible (following r (.back xs d n) q) ps tail := by
  cases qs with
  | nil =>
    constructor
    · rintro ⟨⟨_,ok⟩,_⟩;cases ok
    · simp
  | cons q qs => simp [separate valid];grind

theorem realStep {r : Recent} {part : Phrase} (real : ∀ xs, part ≠ .tail xs) {ps qs}
    (valid : Feasible 16 part) :
    admissible r (part :: ps) qs ↔
      ∃ q ∈ enabled r part, ∃ tail, qs = q::tail ∧
        admissible (following r part q) ps tail := by
  cases part with
  | tail => exact False.elim (real _ rfl)
  | back => exact step valid

theorem end_only (r : Recent) (qs : List Packet) : admissible r [] qs ↔ qs = [] := by
  constructor
  · rintro ⟨⟨_,ok⟩,_⟩;cases ok;rfl
  · rintro rfl;exact ⟨⟨_,.nil _⟩,by simp⟩

theorem forced (a b : Bool) (k : Nat) (qs : List Packet) :
    admissible (prior a) (body b k) qs ↔ a = b ∧ qs = later k := by
  induction k generalizing qs with
  | zero =>
    have fit : Feasible 16 (last b) := by cases b <;> unfold Feasible last <;> decide
    change admissible _ [last b] _ ↔ _
    rw [realStep (by simp [last]) fit,suffix]
    split <;> simp_all [later,end_only]
  | succ k ih =>
    have fit : Feasible 16 middle := by unfold Feasible middle;decide
    have frame : body b (k+1) = middle :: body b k := by simp [body,List.replicate_succ]
    have same : following (prior a) middle silence = prior a := rfl
    rw [frame,realStep (by simp [middle]) fit,rest]
    change (∃ q ∈ [silence], ∃ tail, qs = q :: tail ∧
      admissible (following (prior a) middle q) (body b k) tail) ↔ _
    simp [same,ih,later,List.replicate_succ,and_comm]

theorem unique (b : Bool) (k : Nat) (qs : List Packet) :
    admissible {} (program b k) qs ↔ qs = schedule b k := by
  have fit : Feasible 16 first := by unfold Feasible first;decide
  have hold : following {} first keep = prior false := rfl
  have push : following {} first move = prior true := rfl
  rw [program,realStep (by simp [first]) fit,front]
  change (∃ q ∈ [keep,move], ∃ tail, qs = q :: tail ∧
      admissible (following {} first q) (body b k) tail) ↔ _
  cases b <;> simp [hold,push,forced,schedule,opening,or_and_right,exists_or]

end RCompress.Brotli.Encode.Late
