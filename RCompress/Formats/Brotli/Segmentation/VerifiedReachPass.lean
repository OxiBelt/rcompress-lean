import RCompress.Formats.Brotli.Segmentation.ProductAction

namespace RCompress.Brotli.Segment

namespace Joint

def iterate (m : Nat) := Graph.gather alphabet (fun a => move a m)

def front : Nat → Nat
  | 0 => 2^code []
  | k+1 => iterate (front k)

def cumulative : Nat → Nat
  | 0 => front 0
  | k+1 => cumulative k ||| front (k+1)

def Reached (n c : Nat) := ∃ xs : Bytes, xs.length = n ∧ paired xs = c
def target (n : Nat) := support cap (front n)
def union (n : Nat) := support cap (cumulative n)

theorem small {n c : Nat} (h : Reached n c) : c < cap := by
  obtain ⟨xs,_,rfl⟩ := h
  exact size (admissible xs)

theorem frontier (n c : Nat) : (front n).testBit c ↔ Reached n c := by
  induction n generalizing c with
  | zero =>
    rw [front,Nat.testBit_two_pow,decide_eq_true_eq]
    constructor
    · intro eq;subst c;exact ⟨[],rfl,rfl⟩
    · rintro ⟨xs,len,rfl⟩
      rw [List.length_eq_zero_iff.mp len];rfl
  | succ n ih =>
    have room : Within (front n) := fun i h => small ((ih _).mp h)
    rw [front,iterate,Graph.includes]
    constructor
    · rintro ⟨a,mem,hit⟩
      obtain ⟨j,prior,rfl⟩ := (together mem room _).mp hit
      obtain ⟨xs,len,rfl⟩ := (ih _).mp prior
      exact ⟨xs++[sample a],by simp [len],by rw [← pushByte,selected mem]⟩
    · rintro ⟨xs,len,rfl⟩
      have live : xs ≠ [] := fun e => by simp [e] at len
      let x := xs.getLast live
      let p := xs.dropLast
      have prior : (front n).testBit (paired p) :=
        (ih _).mpr ⟨p,by simp [p,len],rfl⟩
      refine ⟨tag x,actual x,(together (actual x) room _).mpr ⟨_,prior,?_⟩⟩
      rw [pushByte]
      exact congrArg paired (List.dropLast_concat_getLast live)

theorem ever (n c : Nat) : (cumulative n).testBit c ↔ ∃ k ≤ n, Reached k c := by
  induction n with
  | zero => simp [cumulative,frontier]
  | succ n ih =>
    rw [cumulative,Nat.testBit_or,Bool.or_eq_true,ih,frontier]
    constructor
    · rintro (⟨k,low,h⟩|final)
      · exact ⟨_,by omega,h⟩
      · exact ⟨_,Nat.le_refl _,final⟩
    · rintro ⟨k,low,yes⟩
      by_cases e : k = n+1
      · subst k;exact .inr yes
      · exact .inl ⟨_,by omega,yes⟩

theorem solution (n c : Nat) : c ∈ target n ↔ Reached n c := by
  rw [target,supportExact,frontier]
  exact and_iff_right_of_imp small

theorem allLengths (n c : Nat) : c ∈ union n ↔ ∃ k ≤ n, Reached k c := by
  rw [union,supportExact,ever]
  exact and_iff_right_of_imp (fun ⟨_,_,h⟩ => small h)

end Joint

end RCompress.Brotli.Segment
