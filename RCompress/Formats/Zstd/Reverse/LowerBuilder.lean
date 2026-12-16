import RCompress.Formats.Zstd.Reverse.DemandMinimum

namespace RCompress.Zstd.Backward.Short
open LZ RCompress.Zstd.Backward.Cost

def item (d v : Nat) : Tagged := (.copy d 3,v)

def seed : Option Nat → Option Nat → List Tagged
  | none, none => []
  | some x, none => [item x 1]
  | none, some y => [item y 2]
  | some x, some y => [item y 2,item x 2]

def Uses (ts : List Tagged) (n e : Nat) :=
  copies ts = n ∧ ts.length = n+e ∧ span ts = 3*n+e ∧ adequate ts

theorem compile_nil : compile [] = openKey := rfl

theorem seed_ok (x y : Option Nat) :
    (expand (compile (seed x y))).fresh = some ⟨none,x,y⟩ := by
  cases x <;> cases y <;>
    simp only [seed,Backward.unfold] <;> rfl

theorem cost (x y : Option Nat) : Uses (seed x y) (bit x+bit y) 0 := by
  cases x <;> cases y <;> simp [Uses,seed,item,bit,span,copies,adequate,request,Token.size]

theorem scope {p : Nat → Prop} {x y : Option Nat} (a : InField p x) (b : InField p y) :
    Construct.allowed p (seed x y) := by
  cases x <;> cases y <;> simp [InField,Construct.allowed,seed,item,Fits] at * <;> simp [*]

theorem cons {xs : List Tagged} {n e : Nat} (d v : Nat) (ok : Uses xs n e) :
    Uses (item d v :: xs) (n+1) e := by
  simp only [Uses,span,copies,adequate,item,List.map_cons,List.sum_cons,request,
    List.length_cons,List.forall_mem_cons,Token.size] at *
  exact ⟨by omega,by omega,by omega,by decide,ok.2.2.2⟩

theorem lit {xs : List Tagged} {n e : Nat} (ok : Uses xs n e) :
    Uses ((.lit 0,0) :: xs) n (e+1) := by
  simp only [Uses,span,copies,adequate,List.map_cons,List.sum_cons,request,
    List.length_cons,List.forall_mem_cons,Token.size] at *
  exact ⟨by omega,by omega,by omega,by decide,ok.2.2.2⟩

end RCompress.Zstd.Backward.Short
