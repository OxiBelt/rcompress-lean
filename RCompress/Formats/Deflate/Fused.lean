import RCompress.Formats.Deflate.DynamicEncode
import RCompress.Algorithms.Indexed

/-! Interpret Huffman items as they arrive. Eliminate the intermediate
    token list, retaining a caller-adjustable distance limit for zlib. -/
namespace RCompress.Deflate.Fused
open Wire LZ

def policy (w : Nat) : Limits := ⟨min 32768 w,3,258⟩

def advance (p : Limits) (buf : Buffer) : Token → Option Buffer
  | .lit b => some (buf.push b)
  | .copy d n =>
    if Range p d n ∧ 0 < d ∧ d ≤ buf.size then some (appendCopy buf d n) else none

variable {w k : Nat} {buf res : Buffer} {t : Token} {a h out : Bytes} {p : Limits}
  {ll dd : Alphabet} {bs rest : Bits}

theorem advance_sound (got : advance p buf t = some res) :
    ∃ chunk, Step p buf.toList t chunk ∧ res.toList = buf.toList ++ chunk := by
  cases t with
  | lit b => cases got; exact ⟨[b],rfl,Array.toList_push⟩
  | copy d n =>
    rw [advance] at got
    split at got
    next ok =>
      cases got
      exact ⟨_,⟨ok.1, scalar_length ..,scalar_spec ok.2.1 (by simpa using ok.2.2)⟩,appendCopy_list ..⟩
    next => contradiction

theorem advance_complete (ok : Step p h t a) :
    advance p h.toArray t = some (h ++ a).toArray := by
  cases t with
  | lit b =>
    change a = [b] at ok
    subst a
    rw [advance,Option.some.injEq,← Array.toList_inj,Array.toList_push]
  | copy d n =>
    obtain ⟨range,len,copy⟩ := ok
    have good := And.intro range (And.intro copy.1 (show d ≤ h.toArray.size by simpa using copy.2.1))
    rw [advance,ite_eq_left good,Option.some.injEq,← Array.toList_inj,appendCopy_list]
    change h ++ scalar h d n = h ++ a
    rw [← len, ← copy.unique]

def run (ll dd : Alphabet) (w k : Nat) (buf : Buffer) (bs : Bits) :
    Option (Buffer × Bits) := do
  let (item,r) ← readItem ll dd bs
  match item with
  | none => some (buf,r)
  | some t =>
    if 0 < t.size ∧ t.size ≤ k then
      let next ← advance (policy w) buf t
      run ll dd w (k-t.size) next r
    else none
termination_by k
decreasing_by omega

def Within (ll dd : Alphabet) (w : Nat) (h out : Bytes) (bs : Bits) :=
  ∃ ts, BodySpec ll dd ts bs ∧ Expands (policy w) h ts out

theorem run_sound (got : run ll dd w k buf bs = some (res,rest)) :
    ∃ front out, Within ll dd w buf.toList out front ∧ out.length ≤ k ∧
      bs = front ++ rest ∧ res.toList = buf.toList ++ out := by
  induction k using Nat.strongRecOn generalizing buf bs with
  | ind k ih =>
    rw [run] at got
    obtain ⟨⟨item,r⟩,first,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨code,shape,rfl⟩ := (readItem_exact ..).mp first
    cases item with
    | none =>
      cases more
      exact ⟨code,[],⟨[],.endCode shape,.nil _⟩,Nat.zero_le _,rfl,(List.append_nil _).symm⟩
    | some t =>
      dsimp only at more
      split at more
      next gate =>
        obtain ⟨next,exec,tail⟩ := Option.bind_eq_some_iff.mp more
        obtain ⟨a,head,eq⟩ := advance_sound exec
        obtain ⟨b,z,⟨ts,data,spec⟩,len,rfl,last⟩ := ih (k-t.size) (by omega) tail
        rw [eq] at spec last
        have := head.size
        exact ⟨code ++ b,a ++ z,⟨_,.next shape data,.cons head spec⟩,
          by rw [List.length_append]; omega, (List.append_assoc ..).symm,
          by rw [last,List.append_assoc]⟩
      next => contradiction

theorem run_complete (spec : Within ll dd w h out bs) (le : out.length ≤ k) (rest : Bits) :
    run ll dd w k h.toArray (bs ++ rest) = some ((h ++ out).toArray,rest) := by
  obtain ⟨ts,wire,ok⟩ := spec
  induction ok generalizing bs k with
  | nil =>
    cases wire with
    | endCode stop =>
      obtain ⟨valid,rfl⟩ := item_encoding.mp stop
      rw [run,readItem_emit valid,List.append_nil]
      rfl
  | @cons h t ts a z step _ ih =>
    cases wire with
    | next shape data =>
      obtain ⟨valid,rfl⟩ := item_encoding.mp shape
      rw [List.length_append] at le
      have pos := step.positive
      have size := step.size
      have tail := ih (k := k-t.size) (by omega) data
      rw [run,List.append_assoc,readItem_emit valid]
      simp only [Option.bind_eq_bind,Option.bind_some,show 0 < t.size by omega,
        show t.size ≤ k by omega,and_self,↓reduceIte,advance_complete step,tail,List.append_assoc]

def read (ll dd : Alphabet) (w : Nat) (h : Bytes) (k : Nat) (bs : Bits) :
    Option (Bytes × Bits) :=
  (run ll dd w k h.toArray bs).map (fun (buf,rest) => (buf.toList.drop h.length,rest))

theorem read_iff : read ll dd w h k bs = some (out,rest) ↔
    out.length ≤ k ∧ ∃ front, Within ll dd w h out front ∧ bs = front ++ rest := by
  constructor
  · intro got
    obtain ⟨⟨arr,r⟩,result,done⟩ := Option.map_eq_some_iff.mp got
    obtain ⟨code,x,spec,le,eq,e⟩ := run_sound result
    change arr.toList = h ++ x at e
    simp only [e,List.drop_left,Prod.mk.injEq] at done
    obtain ⟨rfl,rfl⟩ := done
    exact ⟨le,code,spec,eq⟩
  · rintro ⟨le,_,spec,rfl⟩
    simp [read,run_complete spec le]

theorem reference_eq (ll dd : Alphabet) (h : Bytes) (k : Nat) (bs : Bits) :
    read ll dd 32768 h k bs = readCompressed ll dd h k bs := by
  have compare (out : Bytes) (rest : Bits) :
      read ll dd 32768 h k bs = some (out,rest) ↔
      readCompressed ll dd h k bs = some (out,rest) := by
    rw [read_iff,compressed_iff]
    rfl
  cases first : read ll dd 32768 h k bs with
  | some pair => exact ((compare pair.1 pair.2).mp first).symm
  | none =>
    cases second : readCompressed ll dd h k bs with
    | none => rfl
    | some pair => exact first.symm.trans ((compare ..).mpr second)

end RCompress.Deflate.Fused
