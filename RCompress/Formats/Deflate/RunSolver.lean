import RCompress.Algorithms.RunSolver
import RCompress.Formats.Deflate.Partition

namespace RCompress.Deflate.Shortest
open LZ

def runOn {h xs : Bytes} {slots : Nat} (g : Graph) (installed : g = graph h xs slots 32768) :
    Bellman.Solver g fixedPrice :=
  have eq : g.limits = limits := by subst g;rfl
  Bellman.runSolver g (limits := limits) (a := (h ++ xs).toArray) (slots := slots) installed
    (by rw [eq];decide) (by rw [eq];decide) (by rw [eq];exact fixed_ordered) (eq.symm ▸ separate)

def runAware (h xs : Bytes) (slots : Nat) : SolverFor h xs slots 32768 :=
  runOn (graph h xs slots 32768) (h := h) (xs := xs) (slots := slots) rfl

def runs (slots : Nat) (xs : Bytes) :=
  let g := graph [] xs slots 32768
  packOn g (runOn g (h := []) (xs := xs) (slots := slots) rfl)

theorem runs_eq (slots : Nat) (xs : Bytes) :
    runs slots xs = write (runAware [] xs slots) := rfl

theorem runs_roundtrip (slots : Nat) {xs : Bytes} {limit : Nat} (cap : xs.length ≤ limit) :
    inflate limit (runs slots xs) = some xs :=
  inflate_iff.mpr ⟨cap,stream (runAware [] xs slots) _⟩

theorem runs_min (slots : Nat) {xs wire : Bytes} (ok : FixedStream [] xs wire) :
    (runs slots xs).length ≤ wire.length := optimal_bytes _ (Nat.le_refl _) ok

theorem runs_size (slots : Nat) (xs : Bytes) :
    (runs slots xs).length = (adaptive slots xs).length := by
  rw [runs_eq,adaptive_eq,write_size,write_size,optimum_eq _ (Nat.le_refl _),
    optimum_eq _ (Nat.le_refl _)]

end RCompress.Deflate.Shortest
