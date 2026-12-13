import RCompress.Experiments.PeakMap

namespace RCompress.Brotli.Limit.Peak
open Wire Run Run.Aux

structure Design where
  large : Bool
  used : Nat
  lo : 16+1 < used
  hi : used ≤ Limit.maximum large

def widest (flag : Bool) : Design :=
  ⟨flag,Limit.maximum flag,by cases flag <;> decide,Nat.le_refl _⟩

def narrow : Design := ⟨true,544,by decide,by decide⟩
def beyond : Design := ⟨true,545,by decide,by decide⟩

def params (flag : Design) : Distances := ⟨3,120,flag.large⟩

theorem extent (flag : Design) :
    flag.used ≤ (params flag).cutoff 63 ∧ flag.used ≤ (params flag).alphabet ∧ 16+1 < flag.used := by
  have eq : (params flag).cutoff 63 = Limit.maximum flag.large := by
    rw [params];cases flag.large <;> decide +kernel
  have le := flag.hi
  rw [← eq] at le
  exact ⟨le,Nat.le_trans le (Distances.in_alphabet ..),flag.lo⟩

theorem input {m n i : Nat} (lo : i+1 < m) (hi : m ≤ n) : Input n (pair m i) :=
  {paired lo with size := by rw [count m i lo];exact hi}

def distanceCode (flag : Design) := treeOf (pair flag.used 16)

theorem validDistance (flag : Design) : distanceBookOK (params flag) (distanceCode flag) := by
  have ok := extent flag
  have fit := input ok.2.2 ok.2.1
  have valid : (params flag).Physical := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have activeLimit : (book fit).Limited ((params flag).cutoff 63) := by
    rw [Bounded.last_live fit.last (fill_book fit),count _ _ ok.2.2];exact ok.1
  rw [distanceCode,tree_eq fit]
  exact (Bounded.accepted valid (by decide : 13 ≤ 63)
    (prefix_limited (header_read fit [] |>.trans (by rw [tree_eq fit])))).mpr activeLimit

def copiesOf (k : Nat) (bs : Bits) := (List.replicate k bs).flatten

theorem many {n : Nat} {ws : List Nat} (h : Input n ws) (k : Nat) (r : Bits) :
    (Grammar.many (prefixCode n) k).run (copiesOf k (bits ws) ++ r) =
      some (List.replicate k (treeOf ws),r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have step : copiesOf (k+1) (bits ws) = bits ws ++ copiesOf k (bits ws) := by
      rw [copiesOf,List.replicate_succ,List.flatten_cons];rfl
    simp only [Grammar.many,step,List.append_assoc,Grammar.run_bind,header_read h,
      Option.bind_some,ih,Grammar.run_pure,List.replicate_succ]

theorem repeated (k : Nat) (bs : Bits) : (copiesOf k bs).length = k*bs.length := by
  induction k with
  | zero => simp [copiesOf]
  | succ k ih =>
    rw [copiesOf,List.replicate_succ,List.flatten_cons,List.length_append,
      ← copiesOf,ih,Nat.succ_mul,Nat.add_comm]

def lastBooks (flag : Design) :=
  copiesOf 256 (bits (pair 256 0)) ++ (copiesOf 256 (bits (pair 704 136)) ++
    copiesOf 256 (bits (pair flag.used 16)))

theorem lastSize (flag : Design) :
    (lastBooks flag).length =
      256*allowance 256 + 256*allowance 704 + 256*allowance flag.used := by
  simp only [lastBooks,List.length_append,repeated,pair_cost (by decide : 0+1 < 256),
    pair_cost (by decide : 136+1 < 704),pair_cost (extent flag).2.2,Nat.add_assoc]

end RCompress.Brotli.Limit.Peak
