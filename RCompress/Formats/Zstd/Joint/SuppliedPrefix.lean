import RCompress.Formats.Zstd.Joint.PrefixWitness
import RCompress.Formats.Zstd.Joint.FeasiblePrices
import RCompress.Formats.Zstd.Joint.ResidualFilter

namespace RCompress.Zstd.Joined.Stored.Compact.Context
open LZ Box

/-- Terminate a suffix by completing all still unparsed bytes as
    literals. At position zero this is the true terminal charge. -/
def complete (u : Bool) (s : Position) :=
  16 + due u s.key s.prior 0 + (s.late.resolve s.prior).2 + 8*payload u s.prior

def supply (xs : Bytes) (ts : List Token) := xs.map Token.lit ++ ts

theorem pool (xs : Bytes) (ts : List Token) :
    Group.pool (supply xs ts) = xs ++ Group.pool ts := by
  rw [supply,Group.pool,List.filterMap_append,← Group.pool,BitPath.just_literals]
  rfl

theorem groups (xs : Bytes) (ts : List Token) (p : Nat) :
    Group.groups p (supply xs ts) = Group.groups (p+xs.length) ts := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [supply,List.map_cons,List.cons_append,Group.groups,← supply,ih,
      List.length_cons,show p+1+xs.length = p+(xs.length+1) by omega]

theorem copied (xs : Bytes) (ts : List Token) : count (supply xs ts) = count ts := by
  rw [← Joined.count_eq (supply xs ts) 0,groups,Joined.count_eq]

theorem bills (u : Bool) (i n : Nat) :
    due u (classify u i n 0) i 0 + 8*header u n = 8*header u (i+n) := by
  have trend := (litKind u).meter.ordered (Nat.le_add_right n i)
  rw [lit_fee,lit_fee] at trend
  rw [due,classify,Box.actual _ _ _ _ (Nat.le_refl _),lit_fee,lit_fee]
  simp only [delta,Nat.add_zero,Nat.sub_self,Nat.add_comm i n]
  omega

theorem same_due (u : Bool) (i l c : Nat) :
    due u (classify u i l c) i 0 = due u (classify u i l 0) i 0 := by
  simp [due,delta,classify]

theorem prepaid {u : Bool} {x : Ledger} {ts : List Token} {xs : Bytes}
    (align : x.state = atRow u xs.length ts)
    (charge : x.bits + 16 = settled u ts) :
    x.bits + complete u x.state = amount u (supply xs ts) := by
  have h := bills u xs.length (Group.pool ts).length
  have sum : payload u (xs.length+(Group.pool ts).length) =
      payload u xs.length + payload u (Group.pool ts).length := by
    cases u <;> simp [payload]
  rw [amount,copied,pool,List.length_append,← Joined.exact,groups,Nat.zero_add,Joined.exact,
    literalPrice,Stored.terminal,sum,align,complete]
  simp only [settled,collected,paid,atRow,signature,finish,same_due] at charge ⊢
  omega

theorem body_size {ts : List Token} {xs out : Bytes} {x : Ledger}
    (ok : Expands Group.limits xs ts out) (room : (xs++out).length ≤ 131072)
    (u : Bool) (flag : u = Wave.Alphabet.single (xs++out))
    (align : x.state = atRow u xs.length ts) (pay : x.bits + 16 = settled u ts) :
    (x.bits + complete u x.state)/8 = (body (supply xs ts)).length := by
  have whole : Expands Group.limits [] (supply xs ts) (xs++out) :=
    connect (LZ.literals ..) ok
  rw [prepaid align pay,flag,scaled whole,stored whole room]

theorem at_root (u : Bool) (x : Position) (root : x.prior = 0) :
    complete u x = 16+(x.late.resolve 0).2 := by
  cases u <;> simp [complete,due,delta,payload,root]

end RCompress.Zstd.Joined.Stored.Compact.Context
