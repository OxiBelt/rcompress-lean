import RCompress.Cost.BookFloor

namespace RCompress.Brotli.Write.Train
open Wire PrefixCode

variable {n : Nat} {xs : List Nat} {a b : Book}

theorem regular_bill {c : Code} {ws : List Nat} (valid : Run.Aux.Canonical c ws)
    (ok : ∀ i ∈ xs, b.Agrees c i) :
    cost b xs = bill ws xs ∧ ∀ i ∈ xs, 0 < width ws i := by
  constructor
  · rw [cost,bill]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i mem
    rw [(ok i mem).2,(valid i).2,book_size]
  · exact fun i mem => (valid i).1.mp (ok i mem).1

theorem single_uniform {i : Nat} (valid : ∀ s ∈ xs, b.Agrees (.single i) s) : Uniform xs := by
  apply List.all_eq_true.mpr
  intro s mem
  have head : xs.headD 0 ∈ xs := by cases xs <;> simp_all
  have eq : i = s := (valid s mem).1
  have first : i = xs.headD 0 := (valid _ head).1
  exact beq_iff_eq.mpr (eq.symm.trans first)

theorem competitive (room : n ≤ 32768) (source : Source n xs)
    (trained : build 15 n xs = some a) (rival : b.Sends n xs) :
    cost a xs ≤ cost b xs ∧
    price a xs + min (4+alphabetBits n) 12 ≤ price b xs + a.bits.length := by
  obtain ⟨c,read,live⟩ := rival
  obtain ⟨minimum,form⟩ := facts read
  have payload : cost a xs ≤ cost b xs := by
    by_cases same : Uniform xs
    · rw [build,ite_eq_left same] at trained
      cases trained;rw [(mono source same).2];exact Nat.zero_le _
    · obtain ⟨y,hit,_,low,_⟩ := build_ok (depth := 15) (by decide) room (Nat.le_refl _) source
      rw [trained] at hit;cases hit
      rcases form with ⟨i,rfl⟩|⟨ws,_,fit,_,words⟩
      · exact False.elim (same (single_uniform live))
      · obtain ⟨eq,allowed⟩ := regular_bill words live
        rw [eq]
        exact Nat.le_trans low (optimal (by decide) room source.2 fit allowed)
  exact ⟨payload,by unfold price;omega⟩

theorem additive (room : n ≤ 32768) (source : Source n xs)
    (trained : build 15 n xs = some a) (rival : b.Sends n xs) :
    price a xs + min (4+alphabetBits n) 12 ≤ price b xs + 38 + 4*n := by
  obtain ⟨_,hit,_,_,bound⟩ := build_ok (depth := 15) (by decide) room (Nat.le_refl _) source
  rw [trained] at hit;cases hit
  have := (competitive room source trained rival).2
  omega

theorem uniform_best (source : Source 256 xs) (same : Uniform xs) (rival : b.Sends 256 xs) :
    price (Book.singleton 256 (xs.headD 0)) xs ≤ price b xs := by
  obtain ⟨c,read,_⟩ := rival
  have low : 12 ≤ b.bits.length := (facts read).1
  have header : (Book.singleton 256 (xs.headD 0)).bits.length = 12 :=
    Brotli.Uniform.leaf_length _ _
  rw [price,header,(mono source same).2,price];omega

end RCompress.Brotli.Write.Train
