import RCompress.Core.TapeReach
import RCompress.Pipeline.BrotliCommit

namespace RCompress.Brotli.Rolling
open LZ Resume

/-- Preserve both context bytes even in a hand-built environment
    with a tiny copy window. -/
def capacity (e : Environment) := max 2 e.window

structure Bank where
  tape : Tape := ⟨Ring.create 0,#[]⟩
  delivered : Nat := 0
  recent : Recent := {}
  deriving Repr, BEq

def Bank.size (b : Bank) := b.delivered + b.tape.out.size

def Bank.prior (b : Bank) (d : Nat) := if d ≤ b.size then b.tape.back d else 0

def Bank.add (b : Bank) (xs : Bytes) := {b with tape := b.tape.append xs}

def Bank.emit (b : Bank) (w : Nat) : Bank := ⟨b.tape.drain w,b.size,b.recent⟩

def Bank.Valid (b : Bank) (w : Nat) (sent : Bytes) (h : History) :=
  b.tape.Staged w sent h.bytes.toList ∧ b.delivered = sent.length ∧ b.recent = h.recent

def Bank.recover (b : Bank) (sent : Bytes) : History :=
  ⟨sent.toArray ++ b.tape.out,b.recent⟩

variable {w : Nat} {b : Bank} {sent : Bytes} {h : History}

theorem initial (w : Nat) : Bank.Valid {} w [] {} := ⟨⟨Ring.blank w,rfl⟩,rfl,rfl⟩

theorem Bank.Valid.size (ok : b.Valid w sent h) : b.size = h.bytes.size := by
  have eq := ok.1.size.2.2
  rw [Array.length_toList] at eq
  rw [Bank.size,ok.2.1,eq]

theorem Bank.Valid.recover (ok : b.Valid w sent h) : b.recover sent = h := by
  obtain ⟨⟨_,eq⟩,_,same⟩ := ok
  have bytes : sent.toArray ++ b.tape.out = h.bytes := by
    rw [← Array.toList_inj];simpa using eq.symm
  rw [Bank.recover,same,bytes]

theorem Bank.Valid.prior (ok : b.Valid w sent h) (d : Nat) (small : d ≤ w) :
    b.prior d = h.prior d := by
  rw [Bank.prior,ok.size,History.prior]
  split
  next valid =>
    have bound := ok.1.available
    rw [Array.length_toList] at bound
    rw [ok.1.read (by omega),Array.length_toList,Array.getElem?_toList]
  next => rfl

theorem Bank.Valid.add (ok : b.Valid w sent h) (xs : Bytes) :
    (b.add xs).Valid w sent (h.put xs) :=
  ⟨by rw [History.put_list];exact ok.1.append _,ok.2⟩

theorem Bank.Valid.emit (ok : b.Valid w sent h) :
    (b.emit w).Valid w (sent++b.tape.out.toList) h := by
  rw [← ok.1.2]
  exact ⟨ok.1.drain,by rw [Array.length_toList];exact ok.size,ok.2.2⟩

theorem Bank.Valid.space (ok : b.Valid w sent h) :
    b.tape.base.cells.size = min w b.delivered ∧
    (b.emit w).tape.base.cells.size = min w h.bytes.size ∧
    (b.emit w).tape.out.size = 0 := by
  have a := ok.1.size
  have b := ok.emit.1.size
  simp only [← ok.1.2,Array.length_toList] at b
  exact ⟨ok.2.1.symm ▸ a.1,b.1,rfl⟩

end RCompress.Brotli.Rolling
