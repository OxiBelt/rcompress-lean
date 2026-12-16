import RCompress.Formats.Zstd.Reverse.DeferredTransition
import RCompress.Formats.Zstd.Reverse.DeferredAccount

namespace RCompress.Zstd.Backward.Deferred.Pattern
open LZ

def scan (ts : List Token) := ts.foldr update nil

theorem exact (ts : List Token) : (scan ts).Valid ∧ (scan ts).book = pending ts := by
  induction ts with
  | nil => exact ⟨by simp [Valid,targets,scan],rfl⟩
  | cons t ts ih =>
    change (update t (scan ts)).Valid ∧ (update t (scan ts)).book = (Deferred.next t (pending ts)).1
    exact ⟨valid ih.1 _,(commutes ih.1 _).trans (by rw [ih.2])⟩

theorem recovers (ts : List Token) : read (pending ts) = scan ts := by
  rw [← (exact ts).2]
  exact roundtrip (exact ts).1

theorem canonical (ts : List Token) : (read (pending ts)).book = pending ts := by
  rw [recovers,(exact ts).2]

theorem shape_eq {ts us : List Token} :
    pending ts = pending us ↔ scan ts = scan us :=
  ⟨fun h => by rw [← recovers,h,recovers],fun h => by rw [← (exact ts).2,h,(exact us).2]⟩

def prependOne (t : Token) (s : Pattern × Nat) : Pattern × Nat :=
  let z := Deferred.next t s.1.book
  (update t s.1,z.2+s.2)

def build (ts : List Token) := ts.foldr prependOne (.nil,0)

def price (ts : List Token) (r : Repeats) (l : Nat) :=
  let z := build ts
  z.2+due z.1.book r l

theorem computed (ts : List Token) : build ts = (scan ts,(report ts).paid) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change prependOne t (build ts) = _
    rw [ih,prependOne]
    simp only [(exact ts).2,pending]
    rfl

theorem closes (ts : List Token) (r : Repeats) (l : Nat) :
    price ts r l = Seq.offsetPrice (Anchor.predict r (asks l ts)) := by
  rw [price,computed,← Deferred.exact]
  simp only [(exact ts).2,Deferred.finish]

end RCompress.Zstd.Backward.Deferred.Pattern
