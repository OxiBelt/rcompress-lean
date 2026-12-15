import RCompress.Formats.Gzip.GScanModel

namespace RCompress.Envelope

/-- A lossless representation of suspended states may include
    bit patterns which the compressor of states never produces. -/
structure Repack (σ τ : Type) where
  pack : σ → τ
  restore : τ → σ
  left : ∀ s, restore (pack s) = s

namespace Repack
variable {σ τ : Type}

def step (m : Repack σ τ) (p : Processor σ) (t : τ) (xs : Bytes) :=
  (p.feed (m.restore t) xs).map m.pack

theorem keep (m : Repack σ τ) (p : Processor σ) {t u : τ} {xs out : Bytes}
    (ok : p.valid (m.restore t)) (got : m.step p t xs = .more out u) :
    p.valid (m.restore u) := by
  rw [step] at got
  cases hit : p.feed (m.restore t) xs with
  | more data s =>
    rw [hit,Result.map] at got
    cases got
    rw [m.left]
    exact p.keep ok hit
  | _ => rw [hit] at got;contradiction

theorem after (m : Repack σ τ) (p : Processor σ) (x : Result σ) (ys : Bytes) :
    ((x.map m.pack).after (m.step p) ys).view = (x.after p.feed ys).view := by
  cases x with
  | more data s => rw [Result.map,Result.after,step,m.left,Result.view_add,Result.view_map,
      Result.after,Result.view_add]
  | _ => rfl

def processor (m : Repack σ τ) (p : Processor σ) : Processor τ where
  feed := m.step p
  valid t := p.valid (m.restore t)
  keep := m.keep p
  balance := by
    intro s ok xs ys
    rw [step,Result.view_map,p.balance ok,step,m.after]

theorem chunks (m : Repack σ τ) (p : Processor σ) (s : σ) (ps : List Bytes) :
    (m.processor p).consume (m.pack s) ps = (p.consume s ps).map m.pack := by
  induction ps generalizing s with
  | nil => change m.step p _ [] = _;rw [step,m.left];rfl
  | cons x xs ih =>
    have beginPacket : (m.processor p).feed (m.pack s) x = (p.feed s x).map m.pack := by
      change m.step p _ _ = _
      rw [step,m.left]
    rw [Processor.consume,Processor.consume,beginPacket]
    cases p.feed s x with
    | more data u =>
      dsimp only [Result.map]
      rw [ih]
      cases p.consume u xs <;> rfl
    | _ => rfl

end Repack
end RCompress.Envelope

namespace RCompress.Gzip.Resume.Narrow
open Envelope Wire

def shell : Wrapper State Unit SumSize where
  header := scanner
  params _ := {}
  history _ := []
  integrity := crc

abbrev Unpacked := Port State Unit (Body SumSize)

inductive Saved where
  | header (word : BitVec 50) (left : Nat)
  | body (state : Body SumSize)

def representation : Repack Unpacked Saved where
  pack
    | .scan g k => .header (code.pack g) k
    | .run s => .body s
  restore
    | .header w k => .scan (code.expand w) k
    | .body s => .run s
  left := by
    rintro (_|v)
    · simp [Scanner.StatusWord.inverse]
    · rfl

def decoder := representation.processor shell.machine.processor

def initial (k : Nat) := representation.pack (shell.machine.initial k)

def run (k : Nat) (ps : List Bytes) := decoder.consume (initial k) ps

theorem packets (k : Nat) (ps : List Bytes) :
    run k ps = (shell.run k ps).map representation.pack :=
  representation.chunks ..

theorem same_member (k : Nat) (xs : Bytes) :
    shell.read k xs = Incremental.wrapper.read k xs := by
  rw [Wrapper.read,Wrapper.read,Setup.whole,Setup.whole]
  have eq : shell.machine.header.read xs = Incremental.wrapper.machine.header.read xs := same xs
  rw [eq]
  rfl

theorem member (k : Nat) (ps : List Bytes) :
    (run k ps).extract = (Incremental.wrapper.run k ps).extract := by
  rw [packets,Result.map_extract,Wrapper.composed,Wrapper.composed,same_member]

theorem result {k n : Nat} {ps : List Bytes} {out tail : Bytes} :
    (run k ps).extract = some (out,n,tail) ↔
      n = k-out.length ∧ readMember k ps.flatten = some (out,tail) := by
  rw [member,Incremental.result]

theorem tail_iff {k : Nat} {ps : List Bytes} {out tail : Bytes} :
    ((run k ps).extract.map fun (bs,_,xs) => (bs,xs)) = some (out,tail) ↔
      readMember k ps.flatten = some (out,tail) := by
  simp only [Option.map_eq_some_iff,Prod.exists,result,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,⟨_,hit⟩,rfl,rfl⟩
    exact hit
  · intro ok
    exact ⟨_,_,_,⟨rfl,ok⟩,rfl,rfl⟩

end RCompress.Gzip.Resume.Narrow
