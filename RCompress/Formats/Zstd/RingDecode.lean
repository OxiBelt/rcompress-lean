import RCompress.Formats.Zstd.RingPart
import RCompress.Core.RingBulk

namespace RCompress.Zstd.SplitReplay
open LZ

def replay (src : Sources) (old : Tracks) (history : Ring) (written k : Nat) :
    List Block → Option (Bytes × Tracks)
  | [] => some ([],old)
  | b::bs => do
    let (xs,s) ← buffered src old history written k b
    if bs.isEmpty then
      some (xs.toList,s)
    else
      let state := history.bulk src.ceiling xs
      let (out,t) ← replay src s state (written+xs.size) (k-xs.size) bs
      some (xs.toList ++ out,t)

variable {src : Sources} {ring : Ring} {h : Bytes}

theorem replay_eq (kept : ring.Growing src.ceiling h) (t : Tracks) (k : Nat) (bs : List Block) :
    replay src t ring h.length k bs = blocks src.ctx t h k bs := by
  induction bs generalizing h ring t k with
  | nil => rfl
  | cons b bs ih =>
    rw [replay,blocks,exact kept]
    cases part src.ctx t h k b with
    | none => rfl
    | some value =>
      obtain ⟨xs,u⟩ := value
      have next := kept.bulk xs.toArray
      rw [List.toList_toArray] at next
      have tail := ih next u (k-xs.length)
      rw [List.length_append] at tail
      cases bs with
      | nil => simp [blocks]
      | cons x bs =>
        simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,
          List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.size_toArray]
        rw [tail];rfl

def single (p : Policy) (k : Nat) : Frame → Option Bytes
  | .skip .. => some []
  | .standard h bs cs => do
    if h.window ≤ p.maxWindow then
      let d ← chooseDictionary p h.dictionary
      let (out,_) ← replay (source p h d) d.tracks (Ring.create 0) 0 k bs
      if lengthOK h.content out.length ∧ check out h.checksum cs then some out else none
    else none

theorem single_eq (p : Policy) : single p = decodeFrame p := by
  funext k f
  cases f with
  | skip => rfl
  | standard h bs cs =>
    rw [single,decodeFrame]
    split
    · cases chooseDictionary p h.dictionary with
      | none => rfl
      | some d =>
        have eq := replay_eq (src := source p h d) (Ring.blank _) d.tracks k bs
        rw [context_eq] at eq
        simp only [Option.bind_eq_bind,Option.bind_some,bounded_blocks_eq]
        rw [show replay (source p h d) d.tracks (Ring.create 0) 0 k bs = _ from eq]
    · rfl

def decode (p : Policy) (k : Nat) (xs : Bytes) : Option Bytes := do
  if xs = [] then none else
    let frames ← readSeries (xs.length/8) xs
    concatenate (single p) k frames

theorem decode_eq : decode = Zstd.decode := by
  funext p k xs
  rw [decode,Zstd.decode,single_eq]

end RCompress.Zstd.SplitReplay
