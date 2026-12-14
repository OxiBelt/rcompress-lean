import RCompress.Formats.Brotli.BudgetFold
import RCompress.Formats.Brotli.AddressCopy

namespace RCompress.Brotli.Retention
open Resize LZ

def suffix (d : Buffer) (k : Nat) := (d.toList.drop (d.size-k)).toArray

def restrictSources (s : Sources) (k : Nat) := {s with lz := suffix s.lz k}

def change (e : Environment) (b k : Nat) := {e with window := b, sources := restrictSources e.sources k}

variable {d : Buffer} {k b j n : Nat} {s : Sources} {e : Environment}
  {h out : History} {v : Reference}

theorem suffix_size (ok : k ≤ d.size) : (suffix d k).size = k := by
  simp [suffix];omega

theorem head (ok : k ≤ d.size) (live : j ≤ k) (n : Nat) :
    dictionaryHead (suffix d k) j n = dictionaryHead d j n := by
  rw [dictionaryHead,dictionaryHead,suffix_size ok,suffix,List.toList_toArray,
    List.drop_drop,show d.size-k+(k-j) = d.size-j by omega]

theorem crossing_eq (ok : k ≤ d.size) (live : j ≤ k) (h : Buffer) (back n : Nat) :
    fromDictionary (suffix d k) h back j n = fromDictionary d h back j n := by
  rw [← Array.toList_inj,dictionary_replay,dictionary_replay,head ok live]

theorem restrict_order (s : Sources) (k ctx : Nat) :
    (restrictSources s k).order ctx = s.order ctx := rfl

theorem copy_same (cap : k ≤ e.sources.lz.size)
    (eq : address e.sources.lz.size e.window (site h v) = address k b (site h v))
    (credit : Nat) : copy (change e b k) h v credit = copy e h v credit := by
  let m := h.available e.window
  let l := h.available b
  let r := e.sources.lz.size
  change (if v.distance ≤ m then Address.history v.distance
    else if v.distance ≤ m+r then .shared (v.distance-m)
    else .word (v.distance-m-r-1)) =
    (if v.distance ≤ l then Address.history v.distance
    else if v.distance ≤ l+k then .shared (v.distance-l)
    else .word (v.distance-l-k-1)) at eq
  simp only [copy,change,restrictSources,suffix_size cap]
  by_cases localCopy : v.distance ≤ m
  · have other : v.distance ≤ l := by
      rw [ite_eq_left localCopy] at eq
      split at eq
      · assumption
      · split at eq <;> contradiction
    have lo : v.distance ≤ m+e.sources.lz.size := by omega
    have hi : v.distance ≤ l+k := by omega
    simp only [show h.available e.window = m by rfl,show h.available b = l by rfl,
      localCopy,other,lo,hi,↓reduceIte]
  rw [ite_eq_right localCopy] at eq
  have absent : ¬ v.distance ≤ l := by
    intro contradiction
    rw [ite_eq_left contradiction] at eq
    split at eq <;> contradiction
  rw [ite_eq_right absent] at eq
  simp only [show h.available e.window = m by rfl,show h.available b = l by rfl,
    localCopy,absent,↓reduceIte]
  by_cases inSeed : v.distance ≤ m+r
  · rw [ite_eq_left inSeed] at eq
    split at eq
    next usable =>
      have off := Address.shared.inj eq
      have same : l = m := by omega
      have old : v.distance ≤ m+e.sources.lz.size := inSeed
      have new : v.distance ≤ m+k := by omega
      have keep := crossing_eq cap (by omega : v.distance-m ≤ k) h.bytes v.distance v.length
      simp only [same,old,new,↓reduceIte,keep]
    next => contradiction
  rw [ite_eq_right inSeed] at eq
  split at eq
  · contradiction
  next word =>
    have idx := Address.word.inj eq
    have old : ¬ v.distance ≤ m+e.sources.lz.size := inSeed
    unfold r at idx
    simp only [old,word,↓reduceIte,idx]
    rfl

end RCompress.Brotli.Retention
