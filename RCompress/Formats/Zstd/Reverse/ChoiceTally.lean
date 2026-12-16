import RCompress.Formats.Zstd.Reverse.ChoiceGrammar
import RCompress.Formats.Zstd.Joint.DeferredLiterals

namespace RCompress.Zstd.Backward
open LZ RCompress.Zstd.Quotient RCompress.Zstd.Joined

def move (s : Late) : Tagged → Late × Nat
  | (.lit _,_) => (s.more,0)
  | (.copy _ n,v) =>
    let a := s.resolve 0
    let b := takeMatch a.1 s.done v n
    (b.1,a.2+b.2)

def account : List Tagged → Late × Nat
  | [] => (.raw,0)
  | x::xs =>
    let tail := account xs
    let now := move tail.1 x
    (now.1,now.2+tail.2)

def finish (p : Nat) (xs : List Tagged) : Summary :=
  let flow := account xs
  let header := flow.1.resolve p
  ⟨header.1,flow.2+header.2,Joined.count (tokens xs)⟩

theorem transfer (s : Late) (t : Token) (v : Nat) : (move s (t,v)).1 = (Joined.move s t).1 := by
  cases t <;> rfl

theorem identical (xs : List Tagged) :
    (account xs).1 = (Joined.account (tokens xs)).1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨t,v⟩ := x
    rw [account,Joined.account.eq_def]
    simp only [tokens,List.map_cons,transfer] at *
    rw [ih]

theorem agrees (xs : List Tagged) (p : Nat) :
    tally (commands p xs) = finish p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨t,v⟩ := x
    cases t with
    | lit b =>
      rw [commands,ih]
      simp only [finish,account,move,more,Nat.zero_add,tokens,List.map_cons,Joined.count]
    | copy d n =>
      rw [commands,Joined.last,ih,delayed]
      have status : (account xs).1.done = (Joined.count (tokens xs) == 0) := by
        rw [identical,Joined.tag]
      simp only [finish,account,move,status,tokens,List.map_cons,Joined.count,
        Summary.mk.injEq,true_and,and_true] at *
      omega

end RCompress.Zstd.Backward
