import RCompress.Cost.GroupPhysical

namespace RCompress.Shared.Group.Physical
open Wire Brotli Retention Common Resize Real

def opening := Window.mk 10 true

def probeFile (n : Nat) :=
  Input.mk (pack (opening.wire ++ Sharp.commandEnd true n)) 4

def output (s : Standard) (n : Nat) : History :=
  ⟨(dictionaryHead ((files d).compile s).lz n 4).toArray,({} : Recent).record (One.tag n) n⟩

def env (s : Standard) := environment s.context ((files d).compile s) opening

variable {n c : Nat}

theorem copy (s : Standard) (lo : 4 ≤ n) (hi : n ≤ d) :
    Applies (env s) {} (Sharp.item {} (env s) n) (output s n) ∧
      (output s n).bytes.size = 4 := by
  let dict := ((files d).compile s).lz
  have fit : n ≤ dict.size := by rw [show dict.size = _ from size_eq s d];exact hi
  have len := head_size dict fit 4
  rw [Nat.min_eq_right lo] at len
  refine ⟨?_,by simpa [output,dict] using len⟩
  change CopySpec (env s) (({} : History).put []) (Split.link (env s) {} n 4) (output s n)
  rw [show ({} : History).put [] = {} by rfl]
  refine .shared (j := n) (out := []) (by omega) fit ?_ (.inl lo) ?_ ?_
  · change n = 0+n
    exact (Nat.zero_add _).symm
  · change 0 = 4-n;omega
  · simp only [List.append_nil]
    rfl

theorem trace (s : Standard) (lo : 4 ≤ n) (hi : n ≤ d) :
    Tracked (env s) opening.wire.length {} (output s n)
      (Sharp.commandEnd true n) [⟨0,n⟩] none := by
  have allow := wide (by omega : 0 < n) (by unfold d Witness.dictionary at hi;omega)
  let e := env s
  let op := Sharp.item {} e n
  have done : Traced e (Sharp.coder true n) op.categories (output s n)
      (4-((output s n).bytes.size-({} : History).bytes.size)) (output s n) [] [] := by
    rw [(copy s lo hi).2];exact .endBlock rfl
  have fits : (output s n).bytes.size ≤ ({} : History).bytes.size+4 := by
    rw [(copy s lo hi).2];simp
  have step := Traced.command (by decide : 0 < 4) (Sharp.planned (by omega) allow e {})
    (show 0 < 4 by decide) (copy s lo hi).1 fits done
  have equal : sites {} (Sharp.item {} e n) = [⟨0,n⟩] := rfl
  rw [List.append_nil,List.append_nil,equal] at step
  have block : CompressedTrace e {} 4 (output s n)
      (Sharp.declaration true n ++ Sharp.body n) [⟨0,n⟩] :=
    ⟨_,_,_,_,Sharp.declared allow,step,rfl⟩
  exact .last (.block (Uniform.final_ok (by decide : 0 < 4) (by decide)) (.commands block))

end RCompress.Shared.Group.Physical
