import RCompress.Algorithms.DirectoryCache

namespace RCompress.Container.Access.Cache

def walk : Nat → Region → Nat → Bytes → Nat → Option Nat × Nat
  | 0,s,k,_,acc => (if s.count = 0 then some k else none,acc)
  | fuel+1,s,k,c,acc =>
    if s.count = 0 then (some k,acc)
    else
      let data := load s c
      let current := c++data
      let spent := acc+data.length
      match read s.count current with
      | none => (none,spent)
      | some (fee,n) =>
        if fee ≤ k then walk fuel (s.advance n) (k-fee) (current.drop n) spent
        else (none,spent)

def run (s : Region) (k : Nat) := walk ((s.count+4)/5) s k [] 0

theorem safe {s : Region} {c : Bytes} {fuel : Nat} (ok : Ready s c)
    (enough : s.count ≤ 5*fuel) (k acc : Nat) :
    (walk fuel s k c acc).1 = check s k ∧
    (walk fuel s k c acc).2+c.length ≤ acc+s.count := by
  induction fuel generalizing s c k acc with
  | zero =>
    have eq : s.count = 0 := by omega
    have sum := charge ok
    rw [walk,check,ite_eq_left eq,ite_eq_left eq]
    exact ⟨rfl,by dsimp only;omega⟩
  | succ fuel ih =>
    rw [walk,check]
    have cnt := charge ok
    split
    next empty => exact ⟨rfl,by dsimp only;omega⟩
    next more =>
      dsimp only
      rw [show c++load s c = fill s c by rfl,restore ok]
      cases got : quoteEntry s with
      | none => exact ⟨rfl,by dsimp only;omega⟩
      | some value =>
        obtain ⟨fee,n⟩ := value
        dsimp only
        split
        next can =>
          have new := positive got
          have saved := ih (later ok n) (by omega) (k-fee) (acc+(load s c).length)
          refine ⟨saved.1,?_⟩
          have moved := saved.2
          have eq : (s.advance n).count = s.count-n := rfl
          have size : ((fill s c).drop n).length = min 38 s.count-n := by
            rw [List.length_drop,fill,List.length_append,cnt]
          have := charged_extent got
          omega
        next no => exact ⟨rfl,by dsimp only;omega⟩

theorem bounded (s : Region) (k : Nat) :
    (run s k).1 = check s k ∧ (run s k).2 ≤ s.count := by
  simpa [run] using safe (initial s) (fuel := (s.count+4)/5) (by omega) k 0

end RCompress.Container.Access.Cache
