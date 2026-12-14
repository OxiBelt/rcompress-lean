import RCompress.Formats.Shared.GroupValid

namespace RCompress.Shared.Group
open Wire Brotli Retention Common

def Record.write (r : Record) (lanes c : Nat) : Input :=
  ⟨r.report.annotate r.input.bytes (r.target c) lanes,r.input.limit⟩

structure Product where
  dictionary : Bytes
  files : List Input
  deriving BEq, Repr

/-- Use this projection only with the validated catalog, original
    dictionary and a selected group cut. -/
def Batch.emit (b : Batch) (dict : Bytes) (lanes c : Nat) : Option Product := do
  let patch ← File.cut dict (b.dictionary.lz.length-c)
  return ⟨patch.apply dict,b.records.map (fun r => r.write lanes c)⟩

def rewrite (s : Standard) (large : Bool) (dict : Bytes) (xs : List Input)
    (m : Use) (lanes c : Nat) : Option Product := do
  let b ← plan s large dict xs
  if c ∈ b.front m then b.emit dict lanes c else none

def evaluate (s : Standard) (large : Bool) (dict : Bytes) (x : Input) :=
  decompress s large dict x.limit x.bytes

variable {s : Standard} {large : Bool} {dict : Bytes} {xs : List Input} {b : Batch}
  {m : Use} {lanes c : Nat} {y : Product}

theorem emits (read : plan s large dict xs = some b) (hit : c ∈ b.front m) (lanes : Nat) :
    ∃ dst, b.emit dict lanes c = some dst ∧
      dst.dictionary = (b.dictionary.trim (b.dictionary.lz.length-c)).put ∧
      dst.dictionary.length + c ≤ dict.length ∧
      dst.files.map Input.limit = xs.map Input.limit ∧
      xs.map (evaluate s large dict) = b.records.map (fun r => some r.decoded) ∧
      dst.files.map (evaluate s large dst.dictionary) = b.records.map (fun r => some r.decoded) := by
  obtain ⟨le,each,_⟩ := approved read hit
  obtain ⟨wire,source,valid⟩ := plan_iff.mp read
  obtain ⟨patch,seen,eq,_,_,fee⟩ := File.exact_cut wire (Nat.sub_le b.dictionary.lz.length c)
  refine ⟨⟨patch.apply dict,b.records.map fun r => r.write lanes c⟩,?_,eq,?_,?_,?_,?_⟩
  · rw [Batch.emit,seen];rfl
  · rwa [Nat.sub_sub_self le] at fee
  · rw [← source,List.map_map,List.map_map];rfl
  · rw [← source,List.map_map]
    apply List.map_congr_left
    intro r mem
    obtain ⟨_,_,_,_,_,ok,_⟩ := trimmed_pair wire (valid r mem).2 (each r mem) (valid r mem).1 lanes
    exact ok
  · rw [List.map_map]
    apply List.map_congr_left
    intro r mem
    obtain ⟨_,same,_,_,_,_,ok⟩ := trimmed_pair wire (valid r mem).2 (each r mem) (valid r mem).1 lanes
    rw [seen] at same
    cases same
    exact ok

theorem selected :
    (rewrite s large dict xs m lanes c).isSome ↔
    ∃ b, plan s large dict xs = some b ∧ Common.Efficient b.dictionary.lz.length b.clients m c := by
  constructor
  · intro yes
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨b,read,more⟩ := Option.bind_eq_some_iff.mp hit
    split at more
    next good => exact ⟨_,read,(optimal read).mp good⟩
    next => contradiction
  · rintro ⟨b,read,yes⟩
    have hit := (optimal read).mpr yes
    obtain ⟨_,ok,_⟩ := emits read hit lanes
    simp [rewrite,read,hit,ok]

theorem correct (got : rewrite s large dict xs m lanes c = some y) :
    y.dictionary.length + c ≤ dict.length ∧
    y.files.map Input.limit = xs.map Input.limit ∧
    (∀ x ∈ xs, (evaluate s large dict x).isSome) ∧
    y.files.map (evaluate s large y.dictionary) = xs.map (evaluate s large dict) := by
  obtain ⟨b,read,more⟩ := Option.bind_eq_some_iff.mp got
  split at more
  next good =>
    obtain ⟨_,ok,_,size,limits,old,new⟩ := emits read good lanes
    rw [more] at ok
    cases ok
    refine ⟨size,limits,?_,new.trans old.symm⟩
    intro x mem
    have member := List.mem_map_of_mem (f := evaluate s large dict) mem
    rw [old] at member
    obtain ⟨_,_,eq⟩ := List.mem_map.mp member
    rw [← eq];rfl
  next => contradiction

end RCompress.Shared.Group
