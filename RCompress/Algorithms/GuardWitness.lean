import RCompress.Cost.GuardExact

namespace RCompress.Deflate.Screen.Residual
open LZ

def offset (e : Nat) := if e = 0 then 1 else 2^(e+1)+1

theorem representative {e : Nat} (lt : e < 8) :
    1 ≤ offset e ∧ offset e ≤ 257 ∧ fixedPrice (.copy (offset e) 3) = 12+e := by
  have table : (List.range 8).all (fun k => decide (1 ≤ offset k ∧ offset k ≤ 257 ∧
      fixedPrice (.copy (offset k) 3) = 12+k)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp table _ (List.mem_range.mpr lt))

def copies (count extra : Nat) : List Token :=
  if count = 0 then [] else
    .copy (offset extra) 3 :: List.replicate (count-1) (.copy 1 3)

theorem copied {extra : Nat} (count : Nat) (lt : extra < 8) :
    (copies count extra).length = count ∧ total false (copies count extra) = 10*count ∧
    delta (copies count extra) = 12*count + (if count = 0 then 0 else extra) := by
  by_cases z : count = 0
  · simp [copies,z,total,delta,Bellman.sum]
  have special := (representative lt).2.2
  simp only [copies,z,↓reduceIte,List.length_cons,List.length_replicate,
    total,delta,Bellman.sum,List.map_cons,List.map_replicate,List.sum_cons,
    List.sum_replicate_nat,special,show fixedPrice (.copy 1 3) = 12 from by decide +kernel,
    show ∀ d, fee false (.copy d 3) = 10 from fun _ => by simp [fee]]
  omega

def model (a b c extra : Nat) :=
  List.replicate a (Token.lit 0) ++ List.replicate b (.lit 255) ++ copies c extra

theorem modeled {extra : Nat} (a b c : Nat) (lt : extra < 8) :
    consume start (model a b c extra) =
    ⟨a+b+c,7*a+8*b+10*c,(1+8*a+9*b+12*c+(if c = 0 then 0 else extra))%8⟩ := by
  obtain ⟨len,sum,cost⟩ := copied c lt
  rw [joined first.small]
  have app (xs ys : List Token) : delta (xs++ys) = delta xs+delta ys :=
    by simp [delta,Bellman.sum]
  have pay (xs ys : List Token) : total false (xs++ys) = total false xs+total false ys :=
    by simp [total]
  have each (x : Token) (n : Nat) : delta (List.replicate n x) = n*fixedPrice x :=
    by simp [delta,Bellman.sum,List.map_replicate,List.sum_replicate_nat]
  simp only [model,start,List.length_append,List.length_replicate,len,app,pay,replicated,each,
    sum,cost,Meter.mk.injEq,show fee false (.lit 0) = 7 from rfl,
    show fee false (.lit 255) = 8 from rfl,show fixedPrice (.lit 0) = 8 from rfl,
    show fixedPrice (.lit 255) = 9 from rfl];omega

def realize (s : Meter) :=
  let u := s.sum-7*s.n
  let b := u%3
  let c := u/3
  model (s.n-b-c) b c ((s.phase+8-(1+b+12*c)%8)%8)

theorem enough {s : Meter} (ok : Form s) : consume start (realize s) = s := by
  cases s with
  | mk n a r =>
    obtain ⟨lo,hi,gap,cap,pure⟩ := ok
    simp only [realize,modeled _ _ _ (Nat.mod_lt _ (by decide)),Meter.mk.injEq] at *
    have qty : (a-7*n)%3+(a-7*n)/3 ≤ n := by omega
    split <;> omega

end RCompress.Deflate.Screen.Residual
