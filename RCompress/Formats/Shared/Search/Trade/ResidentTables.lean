import RCompress.Formats.Shared.Search.Trade.InstalledRoute

namespace RCompress.Shared.Search.Trade
open Brotli Share

namespace Frozen
open Length

structure Storage where
  prefixSize : Nat
  banks : List (Nat × List RowPlan)

def store (xs : List Bytes) (limit : Nat) (score : Bill → Nat)
    (s : Standard) (f : Shared.File) : Storage :=
  let ds := sources s f
  ⟨f.lz.length,bases.map fun n => (n,ds.map (build xs limit score n))⟩

def Storage.view (s : Storage) : Length.Index :=
  ⟨s.prefixSize,s.banks.map fun pair => (pair.1,pair.2.map RowPlan.shelf)⟩

def Storage.rows (s : Storage) := s.banks.flatMap Prod.snd
def Storage.account (s : Storage) := (s.rows.map (fun r => r.billed.bits)).sum

theorem staged (xs : List Bytes) (limit : Nat) (score : Bill → Nat)
    (s : Standard) (f : Shared.File) :
    (store xs limit score s f).view = Share.index (select xs limit score) s f := by
  simp [store,Storage.view,List.map_map,Function.comp_def,Share.index,library,shelfEq]

theorem stock (xs : List Bytes) (limit : Nat) (score : Bill → Nat)
    (s : Standard) (f : Shared.File) :
    (store xs limit score s f).rows.length = 28*(sources s f).length := by
  have card (ns : List Nat) :
      ((ns.map fun n => (n,(sources s f).map (build xs limit score n))).flatMap Prod.snd).length =
        ns.length*(sources s f).length := by
    induction ns with
    | nil => simp
    | cons n ns ih =>
      rw [List.map_cons,List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
      simp [Nat.add_comm]
  unfold Storage.rows store
  rw [card]
  simp [bases]

theorem totalLimit (xs : List Bytes) (limit : Nat) (score : Bill → Nat)
    (order : respects score) (s : Standard) {f : Shared.File} {large : Bool} (ok : f.Valid large) :
    (store xs limit score s f).account ≤ 1792*limit := by
  let data := store xs limit score s f
  have le (rs : List RowPlan) (sub : rs ⊆ data.rows) :
      (rs.map (fun r => r.billed.bits)).sum ≤ rs.length*limit := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      have h := sub (List.mem_cons_self (a := r))
      obtain ⟨q,mem,row⟩ := List.mem_flatMap.mp h
      obtain ⟨n,_,rfl⟩ := List.mem_map.mp mem
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp row
      have b := reserved xs limit score order n d
      have rest := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  apply Nat.le_trans (le data.rows (List.Subset.refl _))
  apply Nat.mul_le_mul_right
  have max := (Length.good s ok).2.1
  rw [show data.rows.length = _ from stock xs limit score s f]
  omega

end Frozen

end RCompress.Shared.Search.Trade
