import RCompress.Algorithms.SideShape
import RCompress.Formats.Deflate.BindReceive

namespace RCompress.Deflate.Bind
open Wire LZ Adler.Recover

def keysFor (s : View) := Credit.indices s.tokens

def View.thin (s : View) : Bundle :=
  ⟨s.issue.wire,subsetBytes (keysFor s) (s.newDict.getD [])⟩

def trim (supplied : Option Bytes) (refill k : Nat) (bs : Bytes) :=
  (read supplied refill k bs).map View.thin

def restoreDict (id : Option Nat) (ts : List Token) (values : Bytes) :=
  let js := Credit.indices ts
  id.map fun a => (choose js).patch (place (Credit.bill ts).seed (keep js) values) a

def decodeThin (refill k : Nat) (b : Bundle) := do
  let (id,ts) ← peel refill b.wire
  if (Credit.bill ts).seed ≤ 32768 ∧
      b.side.length = (keep (Credit.indices ts)).length then
    let dict := restoreDict id ts b.side
    Zlib.decode dict k b.wire
  else none

variable {supplied : Option Bytes} {refill k : Nat} {bs xs : Bytes} {s : View}

theorem sparse (s : View) : Sparse (s.newDict.getD []) (keysFor s) := by
  rw [View.newDict,chooseDict]
  split
  next => exact fun i low => False.elim (Nat.not_lt_zero i low)
  next => exact blank (Credit.bill s.tokens).seed (keysFor s) s.keys

theorem Source.range (ok : Source supplied k bs s xs) :
    ∀ j ∈ keysFor s, j < (s.newDict.getD []).length := by
  intro j mem
  rw [ok.measured.2.1]
  exact Credit.below (Credit.membership.mp mem)

theorem Source.saving (ok : Source supplied k bs s xs) :
    s.thin.side.length + (choose (keysFor s)).positions.length = s.issue.side.length := by
  have eq := omits (Credit.unique s.tokens) ok.range
  simp only [View.thin,subsetBytes,Credit.collect,List.length_map,ok.measured.1]
  exact eq

end RCompress.Deflate.Bind
