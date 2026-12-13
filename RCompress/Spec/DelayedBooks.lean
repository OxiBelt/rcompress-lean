import RCompress.Spec.DelayedInput
import RCompress.Spec.SendCheck

namespace RCompress.Brotli.Encode.Late
open Wire PrefixCode

def smallTree (n : Nat) (ids : List Nat) : Write.Book :=
  ⟨low 2 1 ++ simpleBits n ids false,word .shorterFirst (assignSimple n ids false)⟩

def library : Books := ⟨.singleton 256 65,smallTree 704 cmdIds,smallTree 64 distIds⟩

theorem simple (n : Nat) (ids : List Nat) (size : ids.length = 3)
    (range : ∀ i ∈ ids, i < n) (valid : (simpleBook n ids false).isSome)
    (checked : confirms n (smallTree n ids) ids) (events : List Nat) :
    (smallTree n ids).Sends n events ↔ ∀ i ∈ events, i ∈ ids := by
  obtain ⟨a,ok⟩ := Option.isSome_iff_exists.mp valid
  have hit := read_simple ⟨by omega,by omega⟩ (fun _ => rfl) range ok []
  rw [List.append_nil] at hit
  have read : (prefixCode n).run (smallTree n ids).bits = some (a,[]) := hit
  have exact := Bounded.used_ids ⟨by omega,by omega⟩ ok
  constructor
  · rintro ⟨c,w,live⟩ i m
    have seen := (prefixCode n).run_append w []
    rw [List.append_nil,read] at seen;cases seen
    exact (exact i).mp (live _ m).1
  · intro sub
    obtain ⟨c,registered,on⟩ := confirms_iff.mp checked
    exact ⟨_,registered,fun i m => on i (sub i m)⟩

theorem commands (events : List Nat) :
    library.commands.Sends 704 events ↔ ∀ i ∈ events, i ∈ cmdIds :=
  simple 704 cmdIds rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) events

theorem distances (events : List Nat) :
    library.distances.Sends 64 events ↔ ∀ i ∈ events, i ∈ distIds :=
  simple 64 distIds rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) events

theorem permit (qs : List Packet) :
    (∀ q ∈ qs, activePacket q) ↔
    library.commands.Sends 704 (cmdEvents qs) ∧ library.distances.Sends 64 (distEvents qs) := by
  rw [commands,distances]
  constructor
  · intro allowed
    constructor
    · intro i hit
      obtain ⟨q,m,rfl⟩ := List.mem_map.mp hit
      exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (allowed q m)).1
    · intro i hit
      obtain ⟨q,m,e⟩ := List.mem_filterMap.mp hit
      obtain ⟨j,eq,rfl⟩ := Option.map_eq_some_iff.mp e
      have h := (Bool.and_eq_true_iff.mp (allowed q m)).2
      rw [eq] at h;exact List.contains_iff_mem.mp h
  · rintro ⟨cmd,dist⟩ q mem
    simp only [activePacket,Bool.and_eq_true,List.contains_iff_mem]
    refine ⟨cmd _ (List.mem_map_of_mem mem),?_⟩
    cases eq : q.distance with
    | none => rfl
    | some i =>
      exact List.contains_iff_mem.mpr (dist i.code (List.mem_filterMap.mpr ⟨q,mem,by simp [eq]⟩))

end RCompress.Brotli.Encode.Late
