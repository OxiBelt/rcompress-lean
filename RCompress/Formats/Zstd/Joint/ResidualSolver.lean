import RCompress.Formats.Zstd.Joint.ResidualLedger
import RCompress.Formats.Zstd.Joint.PhysicalOracle

namespace RCompress.Zstd.Joined.Stored.Compact
open LZ LZ.Wave LZ.Wave.Joint LZ.Wave.Alphabet

structure Position where
  prior : Nat
  late : Late
  key : Key
  deriving Repr, BEq, DecidableEq, Inhabited

def atRow (u : Bool) (i : Nat) (ts : List Token) : Position :=
  ⟨i,(account ts).1,signature u i ts⟩

def settled (u : Bool) (ts : List Token) := collected u ts + paid u ts

def act (u : Bool) (t : Token) (s : Position) : Position × Nat :=
  let i := s.prior-t.size
  let p := move s.late t
  let k := deposit u i t s.key
  (⟨i,p.1,k.1⟩,p.2+8*payload u (dl t)+k.2)

def tariff (u : Bool) (n : Nat) : Machine Position where
  empty := atRow u n []
  next := act u
  close s := 16 + (s.late.resolve 0).2

theorem cash (u : Bool) (t : Token) (ts : List Token) :
    collected u (t::ts) = collected u ts + (move (account ts).1 t).2 + 8*payload u (dl t) := by
  simp only [collected,lit_grows,account]
  unfold payload
  split <;> omega

theorem step (u : Bool) {t : Token} (enough : Sized t) (ts : List Token) (i : Nat) :
    let p := act u t (atRow u (i+t.size) ts)
    p.1 = atRow u i (t::ts) ∧ p.2 + settled u ts = settled u (t::ts) := by
  have ⟨a,b⟩ := exact u i enough ts
  simp only [act,atRow,Nat.add_sub_cancel,a,settled,cash,account,true_and]
  omega

variable {ts : List Token} {h v : Bytes} {n : Nat}

theorem account_for (u : Bool) (ok : Expands Group.limits h ts v) (fits : v.length ≤ n) :
    let x := (tariff u n).record ts
    x.state = atRow u (n-v.length) ts ∧ x.bits + 16 = settled u ts := by
  induction ok with
  | nil => cases u <;> exact ⟨rfl,rfl⟩
  | @cons h t ts a b head tail ih =>
    rw [List.length_append,head.size] at fits
    have ⟨eq,old⟩ := ih (by omega)
    let i := n-(a++b).length
    have earlier : n-b.length = i+t.size := by
      unfold i;rw [List.length_append,head.size];omega
    rw [earlier] at eq
    have ⟨one,two⟩ := step u (safe head) ts i
    rw [Machine.record]
    simp only [eq]
    refine ⟨one,?_⟩
    change (act u t (atRow u (i+t.size) ts)).2 + ((tariff u n).record ts).bits + 16 = _
    omega

theorem equivalent (u : Bool) (ok : Expands Group.limits h ts v) (fits : v.length ≤ n) :
    (tariff u n).cost ts = amount u ts := by
  have ⟨state,bits⟩ := account_for u ok fits
  rw [Machine.cost,state]
  change ((tariff u n).record ts).bits + (16+((account ts).1.resolve 0).2) = _
  simp only [settled,collected,paid,amount,finish,literalPrice,terminal] at bits ⊢
  omega

def program (r : Request) := tariff (single r.source) r.source.length

def solve (r : Request) := frontier (r.work.solve (program r).tariff)

theorem accurate {r : Request} (small : r.source.length ≤ 131072) : Accurate r (program r) := by
  intro ts ok
  rw [program,equivalent _ ok (Nat.le_refl _),scaled ok,stored ok small]

theorem complete {r : Request} (small : r.source.length ≤ 131072) (wide : 0 < r.width)
    (deep : r.work.Full) (p : Price) :
    p ∈ (solve r).map view ↔ p ∈ Product.reference r :=
  (projection (accurate small) (r.work.full _ wide deep)).trans Product.exact.symm

end RCompress.Zstd.Joined.Stored.Compact
