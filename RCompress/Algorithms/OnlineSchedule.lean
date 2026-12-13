import RCompress.Algorithms.SoloCut

namespace RCompress.Brotli.Encode.Optimal
open Cache

/-- The committed packet list is a reverse output sink. Only the
    pending frames can require decisions from the suffix. -/
structure Cursor where
  pending : Pending
  sink : Option Answer

def Answer.reverse (a : Answer) := Answer.mk a.amount a.packets.reverse

def write (out chunk : Option Answer) : Option Answer := do
  let acc ← out
  let emitted ← chunk
  return ⟨acc.amount+emitted.amount,emitted.packets.reverse ++ acc.packets⟩

def Cursor.start (r : Recent) : Cursor := ⟨Pending.start r,some Optimal.start⟩

def feed (mode : Config) (fees : Rates) (s : Cursor) (q : Phrase) : Cursor :=
  let staged := s.pending.add q
  if staged.ready then
    ⟨Pending.start staged.now.base,write s.sink (staged.resolve mode fees)⟩
  else ⟨staged,s.sink⟩

def close (mode : Config) (fees : Rates) (s : Cursor) :=
  join (s.sink.map Answer.reverse) (s.pending.resolve mode fees)

def online (mode : Config) (fees : Rates) (r : Recent) (ps : List Phrase) :=
  close mode fees (ps.foldl (feed mode fees) (Cursor.start r))

def Stored (mode : Config) (f : Rates) (r : Recent) (ps : List Phrase) (s : Cursor) :=
  ∃ done pending t, ps = done ++ pending ∧ Boundary mode r done t ∧
    Best mode f r done (s.sink.map Answer.reverse) ∧ s.pending.represents t pending

variable {p : Rates} {r : Recent} {w : Nat} {mode : Config} {s : Cursor} {q : Phrase}
  {ps more : List Phrase}

theorem output (out chunk : Option Answer) :
    (write out chunk).map Answer.reverse = join (out.map Answer.reverse) chunk := by
  cases out <;> cases chunk <;> simp [write,Answer.reverse,join,Answer.plus]

theorem initial (mode : Config) (p : Rates) (r : Recent) : Stored mode p r [] (Cursor.start r) :=
  ⟨[],[],r,rfl,Boundary.start mode r,empty mode p r,Pending.begin _⟩

theorem Stored.extend (acc : Stored mode p r ps s) (width : legal w)
    (valid : ∀ x ∈ ps++[q], Feasible w x) : Stored mode p r (ps++[q]) (feed mode p s q) := by
  obtain ⟨done,tail,u,rfl,history,priced,wait⟩ := acc
  rw [List.append_assoc] at valid ⊢
  have next := Pending.append wait q
  simp only [feed]
  split
  next flush =>
    have live := (List.forall_mem_append.mp valid).2
    have boundary := Pending.boundary (mode := mode) width live next flush
    have full := compose priced history (Pending.best (mode := mode) (fees := p) width live next)
    refine ⟨_,[],_,(List.append_nil _).symm,history.join boundary,?_,Pending.begin _⟩
    dsimp only;rw [output];exact full
  next => exact ⟨_,_,_,rfl,history,priced,next⟩

theorem Stored.finish (acc : Stored mode p r ps s) (width : legal w)
    (valid : ∀ x ∈ ps, Feasible w x) : Best mode p r ps (close mode p s) := by
  obtain ⟨done,tail,u,rfl,history,priced,wait⟩ := acc
  exact compose priced history (Pending.best width (List.forall_mem_append.mp valid).2 wait)

theorem Stored.append (acc : Stored mode p r ps s) (width : legal w)
    (valid : ∀ x ∈ ps++more, Feasible w x) :
    Stored mode p r (ps++more) (more.foldl (feed mode p) s) := by
  induction more generalizing ps s with
  | nil => simpa using acc
  | cons x xs ih =>
    have shape : ps++x::xs = (ps++[x])++xs := by simp
    rw [shape] at valid ⊢
    exact ih (acc.extend width (List.forall_mem_append.mp valid).1) valid

theorem online_ok (width : legal w) (valid : ∀ x ∈ ps, Feasible w x)
    (mode : Config) (p : Rates) (r : Recent) : Best mode p r ps (online mode p r ps) := by
  have all := (initial mode p r).append (more := ps) width valid
  exact all.finish width valid

end RCompress.Brotli.Encode.Optimal
