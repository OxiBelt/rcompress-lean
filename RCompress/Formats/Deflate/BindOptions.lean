import RCompress.Algorithms.Credit.SpanStop
import RCompress.Formats.Deflate.BindTrace

namespace RCompress.Deflate.Bind
open Wire LZ Context Inspect

variable {supplied : Option Bytes} {refill k : Nat} {bs xs : Bytes} {s : View}

theorem Source.original (a : Source supplied k bs s xs) :
    Zlib.Stream supplied xs bs := by
  rw [a.exact,a.values]
  exact emitZlib a.valid a.suppliedOK (by rw [← a.active];exact a.grammar)

theorem available :
    (∃ s, read supplied refill k bs = some s) ↔ ∃ xs, Zlib.decode supplied k bs = some xs := by
  constructor
  · rintro ⟨_,hit⟩
    obtain ⟨xs,a⟩ := read_iff.mp hit
    exact ⟨_,Zlib.decode_iff.mpr ⟨a.length,a.original⟩⟩
  · rintro ⟨xs,got⟩
    obtain ⟨le,ok⟩ := Zlib.decode_iff.mp got
    obtain ⟨h,body,hit⟩ := fromZlib ok le 8 []
    rw [List.append_nil] at hit
    obtain ⟨valid,present,eq,out,raw,len,same⟩ := zlib_iff.mp hit
    obtain ⟨ts,form,_⟩ := Context.split.mp raw
    rw [List.append_nil] at eq
    exact ⟨⟨_,_,_,_,_⟩,read_iff.mpr ⟨out,valid,present,rfl,raw,form,len,same.symm,eq⟩⟩

theorem Source.parse (a : Source supplied k bs s xs) :
    Expands (Fused.policy s.header.window) s.history s.tokens xs :=
  a.parsed.output.mp a.grammar

theorem Source.small (a : Source supplied k bs s xs) : (Credit.bill s.tokens).seed ≤ 32768 := by
  have bound (ts : List Token) : (Credit.bill ts).seed ≤ (Credit.bill ts).reach := by
    induction ts with
    | nil => exact Nat.le_refl _
    | cons t ts ih =>
      rw [Credit.cons,Credit.thenDo]
      cases t <;> simp only [Credit.single] <;> omega
  have need := (Credit.possible.mp ⟨_,a.parse⟩).2.2
  exact Nat.le_trans (bound _) (Nat.le_trans need (Nat.min_le_left ..))

def chooseDict (ts : List Token) (values : Bytes) : Option Bytes :=
  if (Credit.bill ts).seed = 0 then none else some (Credit.inflate ts values)

def View.keys (s : View) := Credit.extract 32768 s.tokens s.history.toArray

theorem Source.widen (a : Source supplied k bs s xs) : Expands limits s.history s.tokens xs := by
  have need := (Credit.possible.mp ⟨_,a.parse⟩).2.2
  exact Credit.renew a.parse _ rfl rfl (Nat.le_trans need (Nat.min_le_left ..)) rfl

theorem Source.packed (a : Source supplied k bs s xs) :
    s.keys = Credit.pack s.tokens s.history := by
  have eq := Credit.extract_eq (a := s.history.toArray)
    (p := limits) (ts := s.tokens) (x := xs) (by simpa using a.widen)
  rw [List.toList_toArray] at eq
  exact eq

theorem Source.replace (a : Source supplied k bs s xs) :
    Expands (Fused.policy s.header.window)
      ((chooseDict s.tokens s.keys).getD []) s.tokens xs := by
  rw [chooseDict,a.packed]
  split
  next zero =>
    have same := (detach a.parsed a.grammar).mpr zero
    exact (Credit.same_iff a.parse []).mpr
      ⟨Nat.le_of_eq zero,(Credit.iff_same a.parse (a.parsed.output.mp same)).mp rfl⟩
  next => exact Credit.restore a.parse

end RCompress.Deflate.Bind
