import RCompress.Cost.PrefixMaximum

namespace RCompress.Brotli.Limit.Peak
open Wire PrefixCode Run Run.Aux

def entries := clOrder.map (fun i => if i < 16 then 5 else 2)
def tree := (buildCL 0 entries).getD (.single 0)
def bits (ws : List Nat) := witness 0 entries tree (plain ws)

theorem entriesOk :
    entries.length = 18 ∧ Small entries ∧ area entries = 32 ∧ Closed entries ∧
    (fields entries).length = 70 ∧ ∀ i < 16, regular entries i = some 5 := by
  have got : entries.length = 18 ∧ entries.all (· < 6) = true ∧ area entries = 32 ∧
      entries.getLast? ≠ some 0 ∧ (fields entries).length = 70 ∧
      (List.range 16).all (fun i => regular entries i == some 5) = true := by decide +kernel
  simpa [Small,Closed] using got

theorem active : (lengthCode 0).run (fields entries) = some (tree,[]) ∧
    Known tree (regular entries) := by
  obtain ⟨len,small,full,last,_⟩ := entriesOk
  obtain ⟨c,ok,live⟩ := layout (s := 0) (by omega) small full
  have valid := read_fields (n := 18) (k := 32) (by omega) small (.inl ⟨full,last⟩) []
  rw [List.append_nil] at valid
  have eq : tree = c := by rw [tree,ok];rfl
  rw [eq]
  exact ⟨by simp [lengthCode,valid,Grammar.requireSome,ok],live⟩

variable {ws : List Nat} {n : Nat}

theorem charged (fit : ∀ i ∈ ws, i ≤ 15) :
    Supported tree (plain ws) ∧ (encode tree (plain ws)).length = 5*ws.length := by
  induction ws with
  | nil => exact ⟨by simp [Supported,plain],rfl⟩
  | cons a ws ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp fit
    obtain ⟨on,equal⟩ := (active.2 a 5).mp (entriesOk.2.2.2.2.2 a (by omega))
    obtain ⟨live,count⟩ := ih tail
    have short : extraBits a = 0 := by unfold extraBits;split <;> first | omega | split <;> omega
    have eq : plain (a::ws) = Op.mk a 0::plain ws := rfl
    rw [eq,encode,List.flatMap_cons,List.length_append,Op.wire,List.length_append,
      low_length,← encode,count,List.length_cons]
    exact ⟨List.forall_mem_cons.mpr ⟨on,live⟩,by dsimp;omega⟩

theorem sharp (ok : Input n ws) :
    (prefixCode n).accepts (book ok) (bits ws) ∧ (bits ws).length = allowance ws.length := by
  obtain ⟨_,_,t,prog⟩ := plain_ok ok.bound {}
  obtain ⟨on,len⟩ := charged ok.bound
  refine ⟨transmit (o := ⟨0,entries,0⟩) ok (by decide) active.1 on prog,?_⟩
  rw [bits,witness,List.length_append,List.length_append,low_length,entriesOk.2.2.2.2.1,len,allowance]

/-- A complete main tree whose second active symbol forces the
    description to reach the very last available position. -/
def ends (n : Nat) := [1] ++ List.replicate (n-2) 0 ++ [1]

theorem full {k : Nat} (lo : 2 ≤ k) (hi : k ≤ n) : Input n (ends k) := by
  have fit : ∀ i ∈ ends k, i ≤ 15 := by simp [ends];grind
  refine ⟨by simp [ends];omega,fit,?_,by rw [Closed,ends,List.getLast?_append];simp⟩
  rw [← mass_eq fit]
  simp [mass,ends,List.map_replicate,cost]

theorem maximum {k : Nat} (lo : 2 ≤ k) (hi : k ≤ n) (ceiling : n ≤ 2048) :
    ∃ c xs, (prefixCode n).accepts c xs ∧ c.Limited k ∧ xs.length = allowance k ∧
      ∀ other ys, (prefixCode n).accepts other ys → other.Limited k → ys.length ≤ xs.length := by
  have input := full lo hi
  obtain ⟨read,price⟩ := sharp input
  have len : (ends k).length = k := by simp [ends];omega
  rw [len] at price
  refine ⟨_,_,read,(Bounded.last_live input.last (fill_book input)).mpr (Nat.le_of_eq len),
    price,?_⟩
  intro other ys valid small
  have ok := (prefixCode n).run_append valid []
  simpa [price] using bounded ceiling hi (by omega) ok small

end RCompress.Brotli.Limit.Peak
