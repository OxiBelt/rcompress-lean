import RCompress.Formats.Container.PacketExecution

import RCompress.Formats.Container.Credit
import RCompress.Formats.Container.Roundtrip

namespace RCompress.Container.Stream.Extraction

def peak : List Chunk → Nat
  | [] => 0
  | c::cs => max c.payloadSize (peak cs)

theorem capacity {cs : List Chunk} {cap : Nat} :
    Admitted cap cs ↔ peak cs ≤ cap := by
  induction cs with
  | nil => simp [Admitted,peak]
  | cons c cs ih =>
    rw [peak,Nat.max_le,← ih]
    exact List.forall_mem_cons

/-- Resource charge and largest encoded body belong to the complete
    word. Neither the packet cuts nor the caller's limits appear. -/
def Invoice (p : Policy) (s : Brotli.Standard) (xs : Bytes)
    (a : Archive) (total largest : Nat) :=
  Encodes p s xs a total ∧
    ∃ f, Structure p.profile f xs ∧ largest = peak f.chunks

variable {p : Policy} {s : Brotli.Standard} {k cap j n m : Nat}
  {xs : Bytes} {parts : List Bytes} {a : Archive}

theorem unique {f g : Frame} (one : Structure p.profile f xs)
    (two : Structure p.profile g xs) : f = g :=
  Option.some.inj ((inspect_iff.mpr one).symm.trans (inspect_iff.mpr two))

theorem price : decode p s k cap parts = some (a,j) ↔
    ∃ total largest, Invoice p s parts.flatten a total largest ∧
      total+j = k ∧ largest ≤ cap := by
  rw [accepted]
  constructor
  · rintro ⟨f,t,wire,body,run,done,rfl⟩
    have valid := (run.reprice done 0).2
    rw [Nat.add_zero] at valid
    exact ⟨_,_,⟨⟨f,t,wire,valid,done,rfl⟩,f,wire,rfl⟩,run.balance.symm,capacity.mp body⟩
  · rintro ⟨n,large,⟨⟨f,t,wire,run,done,rfl⟩,g,capture,rfl⟩,rfl,fit⟩
    obtain rfl := unique (p := p) wire capture
    have bill := run.balance
    have charged := (run.reprice done j).2
    rw [show declared f.entries = n by omega] at charged
    exact ⟨f,t,wire,capacity.mpr fit,charged,done,rfl⟩

end RCompress.Container.Stream.Extraction

namespace RCompress.Container.Stream.Extraction

variable {p : Policy} {s : Brotli.Standard} {k cap j n m : Nat}
  {xs : Bytes} {parts : List Bytes} {a : Archive}

theorem Invoice.unique {b : Archive} {w t : Nat} (left : Invoice p s xs a n m)
    (right : Invoice p s xs b w t) : n = w ∧ m = t ∧ a = b := by
  have result := left.1.unique right.1
  obtain ⟨f,one,rfl⟩ := left.2
  obtain ⟨g,two,rfl⟩ := right.2
  rw [Extraction.unique (p := p) one two]
  exact ⟨result.1,rfl,result.2⟩

theorem threshold (ok : Invoice p s xs a n m) (eq : parts.flatten = xs) :
    decode p s k cap parts = if n ≤ k ∧ m ≤ cap then some (a,k-n) else none := by
  apply Option.ext
  rintro ⟨b,j⟩
  rw [price,eq]
  constructor
  · rintro ⟨x,y,h,size,room⟩
    obtain ⟨rfl,rfl,rfl⟩ := ok.unique h
    rw [ite_eq_left (by omega)]
    simp;omega
  · intro h
    split at h
    next fit =>
      cases h
      exact ⟨n,m,ok,by omega,fit.2⟩
    next => contradiction

theorem resegment {more : List Bytes} (eq : parts.flatten = more.flatten) :
    decode p s k cap parts = decode p s k cap more := by
  apply Option.ext
  rintro ⟨a,j⟩
  rw [price,eq,price]

theorem refund {extra : Nat} (hit : decode p s k cap parts = some (a,j)) :
    decode p s (k+extra) cap parts = some (a,j+extra) := by
  obtain ⟨x,y,word,eq,room⟩ := price.mp hit
  exact price.mpr ⟨x,y,word,by omega,room⟩

end RCompress.Container.Stream.Extraction

namespace RCompress.Container.Stream.Extraction

variable {parts : List Bytes} {xs word : Bytes} {k : Nat}

theorem compact (p : Policy) (s : Brotli.Standard)
    (given : parts.flatten = Store.compact p.profile xs)
    (fit : xs.length+3 < 2^63) (room : xs.length ≤ k) :
    archive p s k parts = some (Store.archive xs) := by
  rw [exact,given,Store.compact_roundtrip p s fit room]

theorem indexed (p : Policy) (s : Brotli.Standard)
    (given : parts.flatten = Store.complete p.profile xs)
    (fit : xs.length+54 < 2^63) (room : xs.length ≤ k) :
    archive p s k parts = some (Store.archive xs) := by
  rw [exact,given,Store.complete_roundtrip p s fit room]

theorem brotli (p : Policy) (s : Brotli.Standard)
    (given : parts.flatten = Store.wrap p.profile (.br xs.length) word)
    (stream : Brotli.Stream s.context (Brotli.ordinary s) false word xs)
    (fit : (Store.plain (.br xs.length) word).put.length < 2^63)
    (size : xs.length < 2^63) (room : xs.length ≤ k) :
    archive p s k parts = some (Store.archive xs) := by
  rw [exact,given,Store.br_roundtrip p s stream fit size room]

end RCompress.Container.Stream.Extraction
