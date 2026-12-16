import RCompress.Formats.Brotli.Reference.ConfigurationOracle

import RCompress.Algorithms.SharedIntervals
import RCompress.Formats.Shared.References

namespace RCompress.Brotli.Singleton
open Wire Encode

open Shared

def addressMax := (2^62-16)+64*8355840

theorem staticBounds {n id : Nat} {ds : List Dictionary} {out : Bytes}
    (ref : Static n ds id out) (small : n ≤ 31) (good : ∀ d ∈ ds, wellFormed d) :
    id < Routing.mass n ds ∧ out.length ≤ 541 := by
  induction ref with
  | @first d ds id out hit =>
    have pos := Dictionary.available.mp ⟨_,hit⟩
    rw [Routing.mass]
    exact ⟨by omega,word_bound (good _ List.mem_cons_self) (Dictionary.get_iff.mpr hit) small⟩
  | @later d ds id out start _ ih =>
    have tail := ih (fun x h => good x (List.mem_cons_of_mem _ h))
    rw [Routing.mass]
    omega

/-- Empty LZ history, so the static region begins immediately
    after all external LZ dictionary bytes. -/
def address (file : Shared.File) (id : Nat) := file.lz.length+1+id

structure SourceHit (s : Standard) (large : Bool) (file : Shared.File)
    (n id : Nat) (out : Bytes) : Prop where
  valid : file.Valid large
  low : 4 ≤ n
  high : n ≤ 31
  lookup : ∃ ds, (file.compile s).order 0 = some ds ∧ Static n ds id out

variable {s : Standard} {large : Bool} {file : Shared.File} {n id : Nat} {out : Bytes}

theorem safe (h : SourceHit s large file n id out) :
    0 < address file id ∧ address file id ≤ addressMax ∧
    address file id ≤ wideMax ∧ out.length ≤ 541 := by
  obtain ⟨ds,ok,_,size,well⟩ := Shared.File.compiled_valid (s := s) h.valid (by decide : 0 < 64)
  obtain ⟨ts,ordered,hit⟩ := h.lookup
  rw [ok] at ordered
  cases ordered
  have value := staticBounds hit h.high well
  have slots := Routing.limit n well
  have cap : file.lz.length ≤ 2^62-16 := by
    have total := h.valid.1
    cases large <;> simp [maxPrefix] at total <;> omega
  unfold address addressMax wideMax
  omega

theorem covered (h : SourceHit s large file n id out) :
    (choose (address file id)).Valid (address file id) ∧
    (choose (address file id)).price ≤ 82 :=
  ⟨selection (safe h).1 (safe h).2.2.1,(resource (safe h).1 (safe h).2.2.1).1⟩

end RCompress.Brotli.Singleton
