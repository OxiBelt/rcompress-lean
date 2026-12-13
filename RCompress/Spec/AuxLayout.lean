import RCompress.Algorithms.AuxGrid
import RCompress.Spec.FlatGrammar

namespace RCompress.Brotli.Run.Aux
open PrefixCode Wire

def positions := (List.range 18).map (fun i => clOrder.idxOf i)
def live (ws : List Nat) := (List.range 18).filter fun s => 0 < width ws s

variable {ds es ws : List Nat} {s i n k : Nat} {c : Code}

theorem arranged : positions.Perm (List.range 18) := by
  have checked : (List.range 18).all (fun i => positions.count i == (List.range 18).count i) =
      true := by decide +kernel
  have range : positions.all (· < 18) = true := by decide +kernel
  apply List.perm_iff_count.mpr
  intro i
  by_cases active : i < 18
  · exact beq_iff_eq.mp (List.all_eq_true.mp checked _ (List.mem_range.mpr active))
  have a : i ∉ positions := fun hit => active (of_decide_eq_true (List.all_eq_true.mp range _ hit))
  have b : i ∉ List.range 18 := fun hit => active (List.mem_range.mp hit)
  rw [List.count_eq_zero_of_not_mem a,List.count_eq_zero_of_not_mem b]

theorem padded (fit : ds.length ≤ n) :
    (List.range n).map (width ds) = ds ++ List.replicate (n-ds.length) 0 := by
  apply List.ext_getElem
  · simp [Nat.add_sub_of_le fit]
  intro i h z
  rw [List.getElem_map,List.getElem_range,width]
  by_cases inside : i < ds.length
  · rw [List.getElem_append_left inside,List.getElem?_eq_getElem inside];rfl
  next =>
    have past : ds.length ≤ i := by omega
    rw [List.getElem_append_right past,List.getElem_replicate,List.getElem?_eq_none past];rfl

theorem rearrange (fit : ds.length ≤ 18) :
    (placeLengths ds).Perm (ds ++ List.replicate (18-ds.length) 0) := by
  rw [← padded fit]
  simpa only [positions,placeLengths,List.map_map,Function.comp_def,width] using arranged.map (width ds)

theorem occupancy (fit : s+es.length ≤ 18) (ok : Small es) :
    let ws := placeLengths (List.replicate s 0 ++ es)
    (∀ d ∈ ws, d ≤ 5) ∧ used ws 5 = area es := by
  let xs := List.replicate s 0 ++ es
  have perm := rearrange (ds := xs) (by simpa [xs] using fit)
  have all : ∀ d ∈ placeLengths xs, d ≤ 5 := by
    intro d mem
    rcases List.mem_append.mp (perm.mem_iff.mp mem) with given | extra
    · exact Nat.le_of_lt_succ (padded_small s ok d given)
    · rw [List.eq_of_mem_replicate extra];decide
  refine ⟨all,?_⟩
  change used (placeLengths xs) 5 = _
  rw [← mass_eq all,mass,(perm.map (cost 5)).sum_nat]
  simp [xs,area,mass,cost,List.map_replicate]

theorem remove_zero (ws is : List Nat) :
    area (is.map (width ws)) = area ((is.filter (fun j => 0 < width ws j)).map (width ws)) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases pos : 0 < width ws i
    · simp [pos,ih]
    · have eq : width ws i = 0 := by omega
      simp [eq,show slot 0 = 0 by rfl,ih]

theorem one_mass (fit : ws.length = 18) (single : live ws = [i]) :
    area ws < 32 ∧ i < 18 ∧ 0 < width ws i := by
  have eq := remove_zero ws (List.range 18)
  rw [padded (Nat.le_of_eq fit),fit,Nat.sub_self,List.replicate_zero,List.append_nil] at eq
  rw [live] at single
  have hit := (List.mem_filter.mp (show i ∈ (List.range 18).filter (fun s => 0 < width ws s) by
    rw [single];simp))
  have pos := of_decide_eq_true hit.2
  refine ⟨?_,List.mem_range.mp hit.1,pos⟩
  rw [eq,single,List.map_singleton,area_cons,area_nil,Nat.add_zero,slot,cost,
    ite_eq_right (Nat.ne_of_gt pos)]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (show 5-width ws i < 5 by omega)

theorem layout (fit : s+es.length ≤ 18) (ok : Small es) (full : area es = 32) :
    ∃ c, buildCL s es = some c ∧ Known c (regular (List.replicate s 0 ++ es)) := by
  let ds := List.replicate s 0 ++ es
  let widths := placeLengths ds
  obtain ⟨bound,occupy⟩ := occupancy fit ok
  have filled : used widths 5 = 2^5 := occupy.trans full
  have good : Fits widths 5 := ⟨Nat.le_of_eq filled,bound⟩
  refine ⟨.regular (fastBook .shorterFirst widths good),?_,?_⟩
  · unfold buildCL
    dsimp only
    split
    next one eq =>
      have small := one_mass (ws := widths) (i := one) (by simp [widths,placeLengths]) eq
      have large : area widths = 32 := (mass_eq bound).trans filled
      omega
    next =>
      change complete 5 widths = _
      rw [complete,dite_eq_left good,ite_eq_left filled]
  · intro i k
    change posted (width widths i) = some k ↔ 0 < width widths i ∧
      k = (word .shorterFirst widths i).length
    rw [book_size]
    by_cases eq : width widths i = 0
    · simp [posted,eq]
    · simp [posted,eq,Nat.pos_of_ne_zero eq,eq_comm]

theorem read_fields (fit : es.length ≤ n) (ok : Small es)
    (endRule : (area es = k ∧ Closed es) ∨ (area es < k ∧ es.length = n)) (rest : Bits) :
    (clLengths n k).run (fields es ++ rest) = some (es,rest) := by
  induction es generalizing n k with
  | nil =>
    rcases endRule with ⟨eq,_⟩|⟨_,len⟩
    · subst k;cases n <;> rfl
    · subst n;rfl
  | cons d es ih =>
    cases n with
    | zero => simp at fit
    | succ n =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
      have sz : es.length ≤ n := Nat.le_of_succ_le_succ fit
      have nz : 0 < k := by
        rcases endRule with ⟨eq,last⟩|⟨_,_⟩
        · have pos : 0 < area (d::es) := positive_mass 5 (by simp) last
          omega
        · omega
      rw [area_cons,List.length_cons] at endRule
      have room : ¬ k < cost 5 d := by change ¬ k < slot d;omega
      have next := ih (k := k-cost 5 d) sz tail (by
        rcases endRule with ⟨eq,last⟩|⟨le,len⟩
        · exact .inl ⟨by change area es = k-slot d;omega,
            Closed.tail (xs := [d]) last⟩
        · exact .inr ⟨by change area es < k-slot d;omega,by omega⟩)
      have bits : fields (d::es) = putSmall d ++ fields es := rfl
      simp only [bits,List.append_assoc,clLengths,Nat.ne_of_gt nz,↓reduceIte,Grammar.run_bind,
        small_roundtrip (Nat.le_of_lt_succ head),Option.bind_some,room,next,Grammar.run_pure]

end RCompress.Brotli.Run.Aux
