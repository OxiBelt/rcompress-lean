import RCompress.Formats.Deflate.Learned.DistanceWitness
import RCompress.Formats.Deflate.Learned.LearnedBlock
import RCompress.Algorithms.Waves.TransferWitness

namespace RCompress.Deflate.Learned.Extreme
open LZ RCompress.Wire RCompress.Deflate.Dynamic

def model : Model := ⟨book,_,header⟩

def distances : List Nat :=
  [1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,
    4097,8193,16385]

set_option maxRecDepth 8192 in
theorem active :
    (distances.all fun d => decide (1 ≤ d ∧ d ≤ 16385 ∧ Active book (symbol d))) ∧
    distances.map (fun d => charge book (symbol d)) = prices ∧
    distances.length = 27 := by decide +kernel

theorem copies (ds : List Nat) {n h : Nat} (lo : 3 ≤ n) (hi : n ≤ 258)
    (ok : ∀ d ∈ ds, 0 < d ∧ d ≤ 32768 ∧ d ≤ h) :
    Expands Deflate.limits (List.replicate h 0) (ds.map (fun d => Token.copy d n))
      (List.replicate (ds.length*n) 0) := by
  induction ds generalizing h with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨⟨positive,window,available⟩,rest⟩ := List.forall_mem_cons.mp ok
    have later := ih (h := h+n) (fun e mem =>
      ⟨(rest _ mem).1,(rest _ mem).2.1,Nat.le_trans (rest _ mem).2.2 (Nat.le_add_right ..)⟩)
    rw [← List.replicate_append_replicate] at later
    rw [List.map_cons,List.length_cons,Nat.succ_mul,Nat.add_comm,← List.replicate_append_replicate]
    exact .cons ⟨⟨window,by omega,lo,hi⟩,List.length_replicate,
      Wave.Direct.Shape.zeros positive available n⟩ later

def base := (List.replicate 64 1).map (fun d => Token.copy d 258)
def tail := distances.map (fun d => Token.copy d 3)
def path := Token.lit 0 :: (base++tail)
def source := List.replicate 16594 (0 : UInt8)

theorem valid : Expands Deflate.limits [] path source := by
  have init := copies (List.replicate 64 1) (h := 1) (n := 258) (by decide) (by decide)
    (by intro d h;have := List.eq_of_mem_replicate h;subst d;decide)
  rw [List.length_replicate] at init
  have all := copies distances (h := 16513) (n := 3) (by decide) (by decide) (by
    intro d hit
    have ⟨p,a,_⟩ := of_decide_eq_true (List.all_eq_true.mp active.1 d hit)
    exact ⟨p,by omega,by omega⟩)
  rw [active.2.2] at all
  have full : Expands Deflate.limits (List.replicate 1 0) (base++tail)
      (List.replicate (64*258+27*3) 0) := by
    rw [← List.replicate_append_replicate]
    apply expands_append.mpr
    refine ⟨_,List.replicate (27*3) 0,init,?_,rfl⟩
    rw [List.replicate_append_replicate]
    exact all
  rw [source,show 16594 = 1+(64*258+27*3) by decide,← List.replicate_append_replicate]
  exact .cons (first := [0]) rfl full

set_option maxRecDepth 8192 in
theorem symbols : (Training.right path).all (fun i => decide (0 < width book i)) := by
  decide +kernel

theorem supported : model.Supported path :=
  Training.ready book valid (fun _ hit => dense_literal (Training.left_range valid _ hit))
    (fun _ hit => of_decide_eq_true (List.all_eq_true.mp symbols _ hit))

theorem stream : Deflate.Stream .complete 32768 [] source (model.raw path) :=
  Model.stream supported valid

theorem decode : inflate source.length (model.raw path) = some source :=
  inflate_iff.mpr ⟨Nat.le_refl _,stream⟩

end RCompress.Deflate.Learned.Extreme
