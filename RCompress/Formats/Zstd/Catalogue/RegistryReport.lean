import RCompress.Formats.Zstd.Catalogue.RegistrySeries
import RCompress.Formats.Zstd.Catalogue.RegistryStart

namespace RCompress.Zstd.Catalogue

variable {c : Contract} {es : List Entry} {s : Store c}

def Store.feed (s : Store c) (v : Report.Cursor) : Bytes → Report.Result (Report.Cursor × Bytes)
  | [] => .ok (v,[])
  | b::bs => do
    let (u,x) ← s.step v b
    let (z,y) ← s.feed u bs
    return (z,x++y)

theorem Store.feedEq (s : Store c) (v : Report.Cursor) (xs : Bytes) :
    s.feed v xs = Report.feed s.settings v xs := by
  induction xs generalizing v with
  | nil => rfl
  | cons b bs ih => simp only [Store.feed,Report.feed,Store.stepEq,ih]

def Store.series (s : Store c) (v : Report.Cursor) : List Bytes → Report.Result Bytes
  | [] => Report.close v []
  | xs::parts => do
    let (u,x) ← s.feed v xs
    Report.attach x (s.series u parts)

def Store.file (s : Store c) (k : Nat) (parts : List Bytes) :=
  s.series (Incremental.initial k) parts

theorem Store.seriesEq (s : Store c) (v : Report.Cursor) (parts : List Bytes) :
    s.series v parts = Report.series s.settings v parts := by
  induction parts generalizing v with
  | nil => rfl
  | cons xs parts ih => simp only [Store.series,Report.series,Store.feedEq,ih]

theorem Store.fileEq (s : Store c) (k : Nat) (parts : List Bytes) :
    s.file k parts = Report.file s.settings k parts :=
  s.seriesEq _ _

theorem Store.partition (s : Store c) (k : Nat) {a b : List Bytes} (eq : a.flatten = b.flatten) :
    s.file k a = s.file k b := by
  rw [Store.fileEq,Store.fileEq,Report.sameError _ _ eq]

theorem correct (hit : provision c es = .ok s) {parts : List Bytes} {k : Nat} {out : Bytes} :
    s.file k parts = .ok out ↔ Accepts c es parts.flatten out ∧ out.length ≤ k := by
  rw [Store.fileEq,Report.success,streamIff hit]

end RCompress.Zstd.Catalogue
