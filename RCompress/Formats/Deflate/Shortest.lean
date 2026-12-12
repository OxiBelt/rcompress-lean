import RCompress.Algorithms.SuffixTable
import RCompress.Formats.Deflate.Packed

namespace RCompress.Deflate.Shortest
open LZ Bellman

def graph (h xs : Bytes) (slots depth : Nat) :=
  Graph.indexed limits (h ++ xs).toArray slots depth

abbrev SolverFor (h xs : Bytes) (slots depth : Nat) :=
  Solver (graph h xs slots depth) fixedPrice

variable {h xs : Bytes} {slots depth : Nat} {ts : List Token}

def tokens (solver : SolverFor h xs slots depth) := parse solver h.length

theorem valid (solver : SolverFor h xs slots depth) :
    Expands limits h (tokens solver) xs :=
  (parse_initial ..).mp (Graph.legal_route (parse_valid solver h.length))

theorem possible (h xs : Bytes) (slots depth : Nat) :
    h.length ≤ (graph h xs slots depth).input.size := by simp [graph,Graph.indexed]

theorem total (ts : List Token) : fixedBits ts = sum fixedPrice ts + 10 := by
  rw [fixedBits,sum_bill fixedPrice ts 1]

theorem best_bits (solver : SolverFor h xs slots depth)
    (legal : (graph h xs slots depth).Route h.length ts) :
    fixedBits (tokens solver) ≤ fixedBits ts := by
  rw [total,total]
  exact Nat.add_le_add_right (parse_min solver (possible ..) legal) _

theorem beats_greedy (solver : SolverFor h xs slots depth) :
    fixedBits (tokens solver) ≤ fixedBits (Graph.encode limits slots depth h xs) :=
  best_bits solver (Graph.parse_ok (Graph.greedy (graph h xs slots depth)
    (Graph.order limits _ slots depth)) h.length)

theorem more_depth {d1 d2 : Nat} (a : SolverFor h xs slots d1) (b : SolverFor h xs slots d2)
    (more : d1 ≤ d2) : fixedBits (tokens b) ≤ fixedBits (tokens a) :=
  best_bits b (Graph.monotone_route (g := graph h xs slots d1) more (parse_valid a h.length))

def write (solver : SolverFor h xs slots depth) := Packed.block 64 (tokens solver)

theorem write_size (solver : SolverFor h xs slots depth) :
    (write solver).length = (fixedBits (tokens solver) + 7)/8 := by
  rw [write,Packed.equal _ (fixed_ready (valid solver)),serialized_size]

theorem stream (solver : SolverFor h xs slots depth) (rule : Dynamic.Rule) :
    Stream rule 32768 h xs (write solver) := Packed.wire _ (valid solver) rule

theorem optimal_bytes (solver : SolverFor h xs slots depth) (enough : 32768 ≤ depth)
    {encoded : Bytes} (ok : FixedStream h xs encoded) :
    (write solver).length ≤ encoded.length := by
  have best := LZ.best_valid limits h xs fixedBits
  have route : (graph h xs slots depth).Route h.length _ :=
    (Graph.complete_iff (by decide : 3 ≤ limits.minLength) enough).mpr
      ((parse_initial ..).mpr best)
  have le := best_bits solver route
  have optimal := optimalFixed_min ok
  rw [optimalFixed,serialized_size] at optimal
  rw [write_size]
  omega

theorem optimum_eq (solver : SolverFor h xs slots depth) (enough : 32768 ≤ depth) :
    fixedBits (tokens solver) = fixedBits (LZ.best limits h xs fixedBits) := by
  have best := LZ.best_valid limits h xs fixedBits
  refine Nat.le_antisymm (best_bits solver ?_) (LZ.best_min fixedBits (valid solver))
  exact (Graph.complete_iff (by decide : 3 ≤ limits.minLength) enough).mpr
    ((parse_initial ..).mpr best)

def reference (h xs : Bytes) (slots depth : Nat) :=
  exhaustive (graph h xs slots depth) fixedPrice

def encode (slots depth : Nat) (xs : Bytes) := write (reference [] xs slots depth)

theorem roundtrip (slots depth : Nat) {limit : Nat} (cap : xs.length ≤ limit) :
    inflate limit (encode slots depth xs) = some xs :=
  inflate_iff.mpr ⟨cap,stream (reference [] xs slots depth) _⟩

end RCompress.Deflate.Shortest
