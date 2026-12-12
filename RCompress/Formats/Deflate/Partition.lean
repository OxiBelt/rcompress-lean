import RCompress.Algorithms.PartitionSolver
import RCompress.Formats.Deflate.Interval

namespace RCompress.Deflate.Shortest
open LZ

def changeOn {h xs : Bytes} {slots : Nat} (g : Graph) (installed : g = graph h xs slots 32768) :
    Bellman.Solver g fixedPrice :=
  have eq : g.limits = limits := by subst g;rfl
  have long : 3 ≤ g.limits.minLength := by rw [eq];decide
  let aux := RunEnds.secondary g slots long
  Bellman.partition aux (by subst g;exact Graph.order _ _ _ _) (by subst g;exact aux.split_iff long)
    (by rw [eq];exact fixed_ordered) (eq.symm ▸ separate)

def changing (h xs : Bytes) (slots : Nat) : SolverFor h xs slots 32768 :=
  changeOn (graph h xs slots 32768) (h := h) (xs := xs) (slots := slots) rfl

/-- Keep the installed graph shared by the table builder and both solvers. -/
def packOn (g : Graph) (solver : Bellman.Solver g fixedPrice) :=
  Packed.block 64 (Bellman.parse solver 0)

def adaptive (slots : Nat) (xs : Bytes) :=
  let g := graph [] xs slots 32768
  packOn g (changeOn g (h := []) (xs := xs) (slots := slots) rfl)

theorem adaptive_eq (slots : Nat) (xs : Bytes) :
    adaptive slots xs = write (changing [] xs slots) := rfl

theorem adaptive_roundtrip (slots : Nat) {xs : Bytes} {limit : Nat} (cap : xs.length ≤ limit) :
    inflate limit (adaptive slots xs) = some xs :=
  inflate_iff.mpr ⟨cap,stream (changing [] xs slots) _⟩

theorem adaptive_min (slots : Nat) {xs wire : Bytes} (ok : FixedStream [] xs wire) :
    (adaptive slots xs).length ≤ wire.length := optimal_bytes _ (Nat.le_refl _) ok

theorem adaptive_size (slots : Nat) (xs : Bytes) :
    (adaptive slots xs).length = (compress slots 32768 xs).length := by
  rw [adaptive_eq,compress,write_size,write_size,optimum_eq _ (Nat.le_refl _),
    optimum_eq _ (Nat.le_refl _)]

end RCompress.Deflate.Shortest
