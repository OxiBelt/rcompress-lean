import RCompress.Algorithms.Waves.ShortcutLimit
import RCompress.Algorithms.Waves.RebaseOptimum

namespace RCompress.LZ.Wave.Rebase.Uniform
open Shortcut

def reach (distance : Nat) (m : Mode) := min m.width (2^m.stages * distance)

def Feasible (menu : List Mode) (distance n : Nat) (tasks : List Task) :=
  (tasks.map Task.lanes).sum = n ∧
    ∀ t ∈ tasks, t.mode ∈ menu ∧ 0 < t.lanes ∧ t.lanes ≤ reach distance t.mode

variable {cap d n i : Nat} {menu : List Mode} {xs : List Op} {tasks : List Task}

theorem source (pos : 0 < d) (cap : Nat) (le : i ≤ n) :
    parent (copy cap d n) i = i - ceiling cap d := by
  cases i with
  | zero => simp [parent]
  | succ i =>
    have h := (direct_bound pos i).1
    rw [parent,copy,List.getElem?_map,List.getElem?_range (show i < n from le)]
    change i+1 - offset cap d i = _
    rw [whole];omega

theorem regular (pos : 0 < d) :
    Schedule menu (copy cap d n) tasks ↔
    Schedule menu (List.replicate n (.back (ceiling cap d))) tasks := by
  let a := copy cap d n
  let b := List.replicate n (Op.back (ceiling cap d))
  have len : a.length = n := copySize ..
  have size : b.length = n := List.length_replicate
  have eq (i : Nat) (le : i ≤ n) : parent a i = parent b i :=
    (source pos _ le).trans (descending _ le).symm
  have one : Shortens a b := ⟨len.trans size.symm,fun i h => ⟨1,by decide,(eq i (by omega)).symm⟩⟩
  have two : Shortens b a := ⟨size.trans len.symm,fun i h => ⟨1,by decide,eq i (by omega)⟩⟩
  exact ⟨one.schedule,two.schedule⟩

theorem necessary (ok : Schedule menu xs tasks)
    (eq : xs = List.replicate n (.back d)) : Feasible menu d n tasks := by
  refine ⟨by rw [ok.count.1,eq,List.length_replicate],?_⟩
  induction ok generalizing n with
  | nil => simp
  | @issue x y m rest live valid _ ih =>
    obtain ⟨_,a,b⟩ := List.append_eq_replicate_iff.mp eq
    rw [List.forall_mem_cons]
    refine ⟨⟨live,valid.1,Nat.le_min.mpr ⟨valid.2.1,?_⟩⟩,ih b⟩
    have solved := valid.2.2
    rw [a,uniform] at solved
    exact solved

theorem realize (ok : Feasible menu d n tasks) :
    Schedule menu (List.replicate n (.back d)) tasks := by
  obtain ⟨rfl,all⟩ := ok
  induction tasks with
  | nil => exact .nil
  | cons t ts ih =>
    obtain ⟨here,more⟩ := List.forall_mem_cons.mp all
    obtain ⟨m,k⟩ := t
    have allowed : Allows m (List.replicate k (.back d)) := by
      rw [Allows,List.length_replicate,uniform]
      exact ⟨here.2.1,(Nat.le_min.mp here.2.2).1,
        (Nat.le_min.mp here.2.2).2⟩
    have h := Schedule.issue here.1 allowed (ih more)
    rwa [List.replicate_append_replicate,List.length_replicate] at h

theorem exact (pos : 0 < d) :
    Schedule menu (copy cap d n) tasks ↔ Feasible menu (ceiling cap d) n tasks :=
  (regular pos).trans ⟨fun ok => necessary ok rfl,realize⟩

end RCompress.LZ.Wave.Rebase.Uniform

namespace RCompress.LZ.Wave.Rebase.Uniform
open Shortcut

variable {cap d n : Nat} {menu : List Mode} {a b : List Task}

theorem sum_eq {x y : List Nat} (perm : x.Perm y) : x.sum = y.sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap => simp only [List.sum_cons];omega
  | trans _ _ a b => exact a.trans b

theorem rearrange (pos : 0 < d) (ok : Schedule menu (copy cap d n) a) (perm : a.Perm b) :
    Schedule menu (copy cap d n) b := by
  rw [exact pos] at ok ⊢
  exact ⟨(sum_eq (perm.map Task.lanes)).symm.trans ok.1,
    fun x mem => ok.2 x (perm.mem_iff.mpr mem)⟩

theorem crossing :
    let menu : List Mode := [⟨2,0⟩]
    let p := List.replicate 2 (Task.mk ⟨2,0⟩ 2)
    let actual := Op.byte 65 :: copy 2 1 3
    let model := Op.byte 65 :: List.replicate 3 (.back 2)
    execute [65] actual = some [65,65,65,65] ∧ execute [65] model = execute [65] actual ∧
    Schedule menu model p ∧ ¬ Schedule menu actual p := by
  dsimp only
  rw [← plans,← plans]
  decide +kernel

theorem noReplay : execute [65] (copy 2 1 3) = some [65,65,65] ∧
    execute [65] (List.replicate 3 (.back 2)) = none := by decide +kernel

end RCompress.LZ.Wave.Rebase.Uniform
