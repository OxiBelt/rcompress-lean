import RCompress.Formats.Brotli.Snapshots.Order.ShortOrders

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

/-- A request obtains one permutation from the solver.
    The continuation constructs only the branch that uses it. -/
inductive Plan
  | done (order : List Nat)
  | ask (goal : Aim) (next : List Nat → Plan)

structure Result where
  order : List Nat
  trace : List Aim
  deriving BEq, Repr

def Result.prepend (k : Aim) (r : Result) := { r with trace := k :: r.trace }

def Plan.run (g : Search) : Plan → Result
  | .done order => ⟨order,[]⟩
  | .ask k next =>
    let x := g k
    ((next x).run g).prepend k

namespace Family

def better (f : Family) (u : Nat) (a b : List Nat) :=
  if f.price u a ≤ f.price u b then a else b

theorem resultPrice (f : Family) (u : Nat) (a b : List Nat) :
    f.price u (f.better u a b) = min (f.price u a) (f.price u b) := by
  rw [better]
  split <;> omega

theorem resultPerm (f : Family) (u : Nat) {n : Nat} {a b : List Nat}
    (x : a.Perm (List.range n)) (y : b.Perm (List.range n)) :
    (f.better u a b).Perm (List.range n) := by
  rw [better]
  split <;> assumption

def second (f : Family) (u : Nat) (l r : List Nat) : Plan :=
  let a := f.better u l r
  if (f.point l).refineGap (f.point r) u f.terminal.length f.pages then
    .ask .two (fun c => .done (f.better u a c))
  else .done a

def schedule (f : Family) (n u : Nat) : Plan :=
  .ask .sum fun l =>
    if (f.point l).another u f.terminal.length (bits n) then
      .ask .body (f.second u l)
    else .done l

theorem exactTrace (f : Family) (n u : Nat) (g : Search) :
    let l := g .sum
    let r := g .body
    (f.schedule n u).run g =
      if (f.point l).another u f.terminal.length (bits n) then
        if (f.point l).refineGap (f.point r) u f.terminal.length f.pages then
          ⟨f.better u (f.better u l r) (g .two),[.sum,.body,.two]⟩
        else ⟨f.better u l r,[.sum,.body]⟩
      else ⟨l,[.sum]⟩ := by
  simp only [schedule,Plan.run]
  split
  · simp only [Plan.run,second]
    split <;> rfl
  · rfl

end Family

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
