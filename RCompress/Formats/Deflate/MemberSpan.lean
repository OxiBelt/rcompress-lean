import RCompress.Formats.Deflate.MemberCursor
import RCompress.Formats.Deflate.RepackOne

namespace RCompress.Deflate.Collect
open LZ LZ.Demand Wire Splice

/-- What must survive the member parser. No message bytes or
    per-member tokens are kept in this record. -/
structure Entry where
  raw : Bytes
  segments : List Piece
  info : Inspect.Data
  distance : Nat
  deriving Repr, BEq

def Entry.Meaning (f : Entry) (x : Bytes) :=
  f.info = Inspect.data x ∧ ∃ summary,
    Accept .complete 32768 [] f.raw f.segments summary x ∧ f.distance = summary.reach

def summarize (k : Nat) (ts : List Token) :=
  (forward (Fused.policy 32768) (bothUpdates crcOps (Adler.emitter false))
    (bothModes reflected paired) (CRC.init,Adler.start) [] k ts).map Inspect.project

def payload (budget k : Nat) (c : Cursor) : Option (Entry × Cursor) := do
  let (ps,ts,raw,tail) ← read budget c
  let info ← summarize k ts
  return (⟨raw,ps,info,(Credit.bill ts).reach⟩,tail)

variable {budget k : Nat} {ts : List Token} {bs x : Bytes} {f : Entry} {c : Cursor}
    {v : Inspect.Data}

theorem summary_iff :
    summarize k ts = some v ↔
    ∃ x, Expands (Fused.policy 32768) [] ts x ∧ x.length ≤ k ∧ v = Inspect.data x := by
  have eq := Inspect.expand (pairRule crcRule (Adler.verified false))
    (pairValid (reflected_ok CRC.init) paired_ok) 32768 [] k ts
  change forward _ _ _ (CRC.init,Adler.start) _ _ ts =
    (Live.expand _ _ _ _ ts).map (meaning combined []) at eq
  have value (a : Bytes) : Inspect.project (meaning combined [] a) = Inspect.data a :=
    by simp only [Inspect.project,Demand.project,Inspect.data]
  simp only [summarize,eq,Option.map_map,Option.map_eq_some_iff,Live.expand_iff,
    Function.comp_apply,value]
  simp [and_assoc,eq_comm]

theorem payload_iff (room : 8*bs.length ≤ budget) :
    payload budget k (begin bs) = some (f,c) ↔
      c = begin c.bytes ∧ bs = f.raw++c.bytes ∧ ∃ x, f.Meaning x ∧ x.length ≤ k := by
  constructor
  · intro hit
    obtain ⟨⟨ps,us,raw,rest⟩,got,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨sync,split,pad,layout,short⟩ := (read_iff room).mp got
    obtain ⟨info,stop,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    obtain ⟨_,valid,le,rfl⟩ := summary_iff.mp stop
    exact ⟨sync,split,_,⟨rfl,_,⟨_,_,layout,short,valid,rfl⟩,rfl⟩,le⟩
  · rintro ⟨sync,wire,x,⟨info,_,⟨pad,items,layout,short,ok,rfl⟩,reach⟩,len⟩
    have a := (read_iff room).mpr ⟨sync,wire,pad,layout,short⟩
    have b := (summary_iff (v := f.info)).mpr ⟨_,ok,len,info⟩
    simp only [payload,a,b,Option.bind_eq_bind,Option.bind_some,Option.pure_def,← reach]

theorem Entry.Meaning.sound (ok : f.Meaning x) : Stream .complete 32768 [] x f.raw := by
  obtain ⟨_,_,accept,_⟩ := ok
  exact accept.actual.1

theorem describe (ok : Stream .complete 32768 [] x bs) :
    ∃ f : Entry, f.raw = bs ∧ f.Meaning x := by
  obtain ⟨ps,s,_,valid⟩ := runs ok (Nat.le_refl _)
  exact ⟨⟨bs,ps,Inspect.data x,s.reach⟩,rfl,rfl,s,valid,rfl⟩

end RCompress.Deflate.Collect
