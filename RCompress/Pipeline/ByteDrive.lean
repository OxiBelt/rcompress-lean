import RCompress.Pipeline.BitResume

namespace RCompress.Wire.Machine

variable {σ α : Type}

def drive (m : Machine σ α) (c : Cursor σ) (rev : List α) : Bytes → Result σ α
  | [] => .more rev.reverse c
  | b::bs =>
    match m.reference c [b] with
    | .bad => .bad
    | .more out next => drive m next (out.reverse++rev) bs
    | .done out tail => .done (rev.reverse++out) (tail++bs)

def feed (m : Machine σ α) (c : Cursor σ) := m.drive c []

variable {m : Machine σ α} {s : σ} {bs : Bits} {c c' : Cursor σ} {xs ys : Bytes}
  {out : List α}

theorem driven (ok : m.Ready c) (rev : List α) (xs : Bytes) :
    m.drive c rev xs = (m.reference c xs).add rev.reverse := by
  induction xs generalizing c rev with
  | nil => simp [drive,empty ok,Result.add]
  | cons b xs ih =>
    have bridge : m.reference c (b::xs) = (m.reference c [b]).follow m.reference xs :=
      m.resume c [b] xs
    rw [drive,bridge]
    cases hit : m.reference c [b] with
    | bad => rfl
    | done => rfl
    | more out next =>
      dsimp only
      rw [ih (waiting hit)]
      simp [List.reverse_append,Result.follow,Result.assoc]

theorem feed_eq (ok : m.Ready c) (xs : Bytes) : m.feed c xs = m.reference c xs := by
  rw [feed,driven ok,List.reverse_nil,Result.add_nil]

theorem continued (ok : m.Ready c) (xs ys : Bytes) :
    m.feed c (xs++ys) = (m.feed c xs).follow m.feed ys := by
  rw [feed_eq ok,feed_eq ok,resume]
  cases hit : m.reference c xs with
  | more out next => rw [Result.follow,Result.follow,feed_eq (waiting hit)]
  | _ => rfl

theorem feed_ready (ok : m.Ready c) (hit : m.feed c xs = .more out c') : m.Ready c' :=
  waiting ((feed_eq ok xs).symm.trans hit)

theorem completed (ok : m.Ready c) :
    m.feed c xs = .done out ys ↔ ∃ front pad, m.Trace c.state front out ∧
      pad.length < 8 ∧ c.pending ++ unpack xs = front ++ (pad ++ unpack ys) := by
  rw [feed_eq ok,reference,finish]
  constructor
  · intro hit
    split at hit
    next done =>
      have good := m.sound done
      cases hit
      obtain ⟨front,trace,eq⟩ := good
      obtain ⟨pad,small,tail⟩ := byteTail_spec (m.drain c.state (c.pending++unpack xs)).rest
      exact ⟨front,pad,trace,small,eq.trans (congrArg (front++·) tail)⟩
    next => split at hit <;> contradiction
  · rintro ⟨front,pad,path,short,eq⟩
    rw [eq]
    obtain ⟨done,word,tail⟩ := path.complete (pad++unpack ys)
    rw [ite_eq_left done,word,tail,byteTail_append short]

end RCompress.Wire.Machine
