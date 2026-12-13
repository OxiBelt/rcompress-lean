import RCompress.Cost.TrainRegret

namespace RCompress.Brotli.Write.Train
open PrefixCode

structure Model (n : Nat) (events ws : List Nat) : Prop where
  size : ws.length = n
  fit : Fits ws 15
  full : used ws 15 = 32768
  cover : ∀ i ∈ events, 0 < width ws i

def depths (hist : List Nat) :=
  let live := (PM.active hist).length
  (List.range' 1 15).filter (fun d => live ≤ 2^d)

/-- Discard earlier duplicates then reverse. Deeper caps are tried
    first and a repeated assignment is charged only once. -/
def distinctRows : List (List Nat) → List (List Nat)
  | [] => []
  | w::ws => if w ∈ ws then distinctRows ws else w::distinctRows ws

def bank (hist : List Nat) :=
  (distinctRows ((depths hist).map (PM.sparse hist))).reverse

variable {xs hist ws : List Nat} {n d : Nat}

theorem member {rows : List (List Nat)} : ws ∈ distinctRows rows ↔ ws ∈ rows := by
  induction rows with
  | nil => rfl
  | cons w rows ih =>
    rw [distinctRows]
    split
    next present => simp [ih];grind
    next absent => simp [ih]

theorem no_duplicates (rows : List (List Nat)) :
    (distinctRows rows).Nodup ∧ (distinctRows rows).length ≤ rows.length := by
  induction rows with
  | nil => simp [distinctRows]
  | cons w rows ih =>
    rw [distinctRows,List.length_cons]
    split
    next => exact ⟨ih.1,Nat.le_succ_of_le ih.2⟩
    next absent =>
      rw [List.nodup_cons,member,List.length_cons]
      exact ⟨⟨absent,ih.1⟩,Nat.succ_le_succ ih.2⟩

theorem compact (hist : List Nat) : (bank hist).Nodup ∧ (bank hist).length ≤ 15 := by
  rw [bank,List.length_reverse]
  obtain ⟨unique,le⟩ := no_duplicates ((depths hist).map (PM.sparse hist))
  rw [List.length_map] at le
  have max := List.length_filter_le (fun d => decide ((PM.active hist).length ≤ 2^d))
    (List.range' 1 15)
  exact ⟨(List.reverse_perm _).nodup_iff.mpr unique,Nat.le_trans le max⟩

theorem feasible : d ∈ depths hist ↔ 0 < d ∧ d ≤ 15 ∧ (PM.active hist).length ≤ 2^d := by
  simp only [depths,List.mem_filter,decide_eq_true_eq,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨⟨i,lo,rfl⟩,room⟩;omega
  · rintro ⟨lo,hi,room⟩
    exact ⟨⟨d-1,by omega,by omega⟩,room⟩

theorem in_bank : ws ∈ bank hist ↔ ∃ d ∈ depths hist, PM.sparse hist d = ws := by
  rw [bank,List.mem_reverse,member,List.mem_map]

theorem supported (source : Source n xs) (varied : Uniform xs ≠ true)
    (hit : ws ∈ bank (histogram n xs)) : Model n xs ws := by
  obtain ⟨d,valid,rfl⟩ := in_bank.mp hit
  obtain ⟨pos,hi,room⟩ := feasible.mp valid
  obtain ⟨size,fit,full,live⟩ := training pos room source varied
  have complete := height fit.2 full hi
  exact ⟨size,⟨Nat.le_of_eq complete,fun i m => Nat.le_trans (fit.2 i m) hi⟩,complete,
    fun i m => (live i).mpr m⟩

theorem trained_mem (room : n ≤ 32768) (xs : List Nat) :
    learned 15 n xs ∈ bank (histogram n xs) := by
  have live : (PM.active (histogram n xs)).length ≤ 2^15 :=
    Nat.le_trans (PM.active_bound _) (by rw [histogram_size];exact room)
  exact in_bank.mpr ⟨15,feasible.mpr ⟨by decide,Nat.le_refl _,live⟩,rfl⟩

end RCompress.Brotli.Write.Train
