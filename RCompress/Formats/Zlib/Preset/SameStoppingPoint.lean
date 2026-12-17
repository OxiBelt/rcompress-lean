import RCompress.Formats.Zlib.Preset.RecoveryCost

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

namespace Project
open Deflate

theorem positives {α : Type} (f : α → Option Bytes) (a : Answer) (xs : List α) :
    (measure f a xs).positive =
      (xs.take (measure f a xs).called).countP (fun x => (f x).isSome) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [measure]
    split
    · rfl
    · rw [List.take_succ_cons,List.countP_cons,ih]
      cases (f x).isSome <;> rfl

theorem ambiguity (read : Bytes → Option Bytes) (a : Answer) :
    resolve read a = .ambiguous ↔ a = .ambiguous := by
  cases a with
  | absent | ambiguous => simp [resolve]
  | single z => cases h : read z <;> simp [resolve,h,Answer.add]

variable {t : Task} {body : Bytes} (m : Header) (k : Nat) (xs : List Image)

def screening (t : Task) := screen t m.window k (positions t m.window)

theorem synced (form : Represents t body) :
    Consistent (screening m k t) (cached m.window k body) .absent .absent xs := by
  intro i
  have h := exactTrial form m k (xs.take i)
  rw [trial] at h
  change Project.summarize t m.window k (xs.take i) = .ambiguous ↔
    Catalogue.evaluate m k body (xs.take i) = .ambiguous
  rw [←h,ambiguity]

theorem sameWork (form : Represents t body) :
    let left := measure (screening m k t) .absent xs
    let right := measure (cached m.window k body) .absent xs
    left.called = right.called ∧ left.positive = right.positive := by
  have eq := sameCalls (synced m k xs form)
  refine ⟨eq,?_⟩
  rw [positives,positives,eq]
  apply List.countP_congr
  intro a _
  have yes := matchesWire (w := m.window) (h := a.history m.window) (k := k) form
  simp [screening,screen,cached,yes]

end Project

end Catalogue

end RCompress.Zlib.Preset
