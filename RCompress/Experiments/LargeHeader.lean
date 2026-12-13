import RCompress.Cost.HeaderCeiling

namespace RCompress.Deflate.Live.Large
open Wire PrefixCode RCompress.Deflate.Dynamic

def distances (wide : Bool) := [1,1] ++ List.replicate (if wide then 30 else 28) 0

def tables (wide : Bool) : Books :=
  ⟨List.replicate 256 0 ++ [1,1] ++ List.replicate 28 0,distances wide,
    by decide +kernel,by cases wide <;> decide +kernel⟩

def description (wide : Bool) : Metadata :=
  ⟨286,if wide then 32 else 30,
   [1,2,3,7,4,5,6] ++ List.replicate 10 0 ++ [7,0],by decide +kernel⟩

def seq (w : Bool) := (tables w).literals ++ (tables w).distances

def header (w : Bool) := (description w).bits ++ directBits (description w).alphabet (seq w)

theorem metadata (w : Bool) : (description w).valid .complete := by
  unfold Metadata.valid
  cases w <;> decide +kernel

theorem supported (w : Bool) (s : Nat) (mem : s ∈ seq w) :
    s < 16 ∧ (description w).alphabet.active s ∧
      ((description w).alphabet.word s).length = 7 := by
  have either : s = 0 ∨ s = 1 := by
    simp only [seq,tables,distances,List.mem_append,List.mem_replicate,List.mem_cons,
      List.not_mem_nil,or_false] at mem
    omega
  change s < 16 ∧ 0 < width (scatter (description w).fields) s ∧
    (word .shorterFirst (scatter (description w).fields) s).length = 7
  rw [PrefixCode.book_size]
  rcases either with rfl|rfl <;> cases w <;> decide +kernel

theorem legal (w : Bool) : HeaderSpec .complete (tables w) (header w) := by
  refine .trees (meta_encoding.mpr ⟨metadata w,rfl⟩) ?_ ?_
    (direct_spec _ _ (fun s mem => ⟨(supported w s mem).1,(supported w s mem).2.1⟩)) ?_
  · cases w <;> decide +kernel
  · cases w <;> decide +kernel
  · cases w <;> decide +kernel

theorem size (w : Bool) : (header w).length = if w then 2297 else 2283 := by
  have all (xs : List Nat) (ok : xs ⊆ seq w) :
      (directBits (description w).alphabet xs).length = 7*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [directBits,List.flatMap_cons,List.length_append,(supported w x (ok List.mem_cons_self)).2.2,
        ← directBits,ih (fun _ h => ok (List.mem_cons_of_mem _ h)),List.length_cons]
      omega
  rw [header,List.length_append,meta_size,all _ (fun _ m => m)]
  cases w <;> decide +kernel

theorem reserved_clear : (tables true).distances.length = 32 ∧
    width (tables true).distances 30 = 0 ∧ width (tables true).distances 31 = 0 := by decide +kernel

theorem sharp (b : Books) (bs : Bits) {rule : Rule} (ok : HeaderSpec rule b bs) :
    bs.length ≤ (header true).length ∧
      (b.distances.length ≤ 30 → bs.length ≤ (header false).length) := by
  rw [size,size]
  exact ⟨header_ceiling ok,legacy_ceiling ok⟩

def block (w : Bool) := pack (low 3 5 ++ header w ++ body (tables w).ll (tables w).dd [])

theorem accepts (w : Bool) : decode 8 0 (block w) = some [] := by
  have valid : Ready (tables w).ll (tables w).dd [] := by
    refine ⟨?_,by simp⟩
    change 0 < width (tables w).literals 256
    cases w <;> decide +kernel
  have one : Block .complete 32768 0 [] true []
      (low 3 5 ++ header w ++ body (tables w).ll (tables w).dd []) :=
    .dynamic (legal w) ⟨[],body_encoding.mpr ⟨valid,rfl⟩,.nil _⟩
  rw [decode_eq];exact inflate_iff.mpr ⟨Nat.le_refl _,(StreamBits.last one).pack⟩

end RCompress.Deflate.Live.Large
