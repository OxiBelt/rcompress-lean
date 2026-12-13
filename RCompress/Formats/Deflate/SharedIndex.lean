import RCompress.Algorithms.Slice
import RCompress.Formats.Deflate.BlockChoices

namespace RCompress.Deflate.Split

open LZ Bellman RCompress.Deflate.Dynamic Reprice

structure Index where
  g : Graph
  profile : g.limits = limits
  sorted : g.Ordered

def index (a : Buffer) (slots depth : Nat) : Index :=
  ⟨Graph.indexed limits a slots depth,rfl,Graph.order limits _ slots depth⟩

namespace Index

def primary (x : Index) : Kernel x.g fixedPrice :=
  Kernel.fixed x.g fixedPrice x.sorted (by rw [x.profile];exact fixed_ordered)
    (x.profile.symm ▸ Shortest.separate)

def dynamicKernel (x : Index) (b : Books) (z : Nat) : Kernel x.g (fees b z) :=
  let ds := b.distances.toArray
  let method := Method.guided
  Kernel.orderedRows x.g (fees b z) (x.profile.symm ▸ separate b z)
    (method.rows x.g ds z (method.prepare ds z)) (by
      let t : Reprice.Task [] x.g.input.toList := ⟨x.g,x.profile,by simp⟩
      have eq := method.rows_eq t x.sorted ds z
      apply Eq.trans eq
      cases x with
      | mk g same _ =>
        dsimp only at same ⊢
        cases g with
        | mk l input ix depth =>
          dsimp only at same ⊢
          subst l;rfl)

@[noinline] def evaluate (g : Graph) (ls ds : Array Nat) (z : Nat)
    (k : Kernel g (price ls ds z)) (i n : Nat) :=
  suffix (k.slice i n) i n i

def route (x : Index) (i n : Nat) (ts : List Token) := (x.g.stopAt n).Route i ts

def path (x : Index) (i n : Nat) (b : Books) (z : Nat) :=
  evaluate x.g b.literals.toArray b.distances.toArray z (x.dynamicKernel b z) i n

def text (x : Index) (i n : Nat) := segment x.g.input i n

variable {x : Index} {i n : Nat} {ts : List Token} {b : Books}

structure Inside (x : Index) (i n : Nat) : Prop where
  live : i ≤ n
  valid : n ≤ x.g.input.size

theorem Inside.expands (ok : x.Inside i n) (path : x.route i n ts) :
    Expands limits (LZ.before x.g.input i) ts (x.text i n) := by
  have le := segment_valid ok.live path
  rwa [x.profile] at le

theorem Inside.path_ok (ok : x.Inside i n) (b : Books) (z : Nat) :
    x.route i n (x.path i n b z) ∧
    ∀ other, x.route i n other → paid b z (x.path i n b z) ≤ paid b z other :=
  (x.dynamicKernel b z).suffix_ok ok.valid (Nat.le_refl _) ok.live

def limit (i n : Nat) := 15*(n-i)+1

theorem Inside.support (ok : x.Inside i n) (old : x.route i n ts)
    (active : Ready b.ll b.dd ts) :
    Ready b.ll b.dd (x.path i n b (limit i n)) := by
  obtain ⟨hit,min⟩ := ok.path_ok b (limit i n)
  have cheap := Reprice.below (ok.expands old) active
  have eq : hard (x.text i n) = limit i n := by rw [hard,text,segment_size ok.valid];rfl
  rw [eq] at cheap
  exact ready_below (ok.expands hit) active.1 (Nat.lt_of_le_of_lt (min _ old) cheap)

end Index
end RCompress.Deflate.Split
