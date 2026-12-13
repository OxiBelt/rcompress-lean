import RCompress.Algorithms.AdlerQuick

namespace RCompress.Adler

def inner (p s : Pair) : Pair :=
  let z := diff p s
  let a := difference z.b s.a
  ⟨a,(p.b+a)%modulus⟩

theorem inner_eq (p : Pair) (a b : UInt8) (ok : Reduced p) :
    inner p (run p [a,b]) = run p [a] := by
  have val : (run p [a,b]).b = (p.b+(run p [a]).a+(run p [a,b]).a)%modulus := by
    exact Nat.mod_add_mod (p.b+(run p [a]).a) modulus (run p [a,b]).a
  have eq : difference (difference (run p [a,b]).b p.b) (run p [a,b]).a =
      (run p [a]).a := by
    have h1 : (run p [a]).a < modulus := Nat.mod_lt _ (by decide)
    have h2 : (run p [a,b]).a < modulus := Nat.mod_lt _ (by decide)
    rw [val]
    unfold Reduced difference modulus at *
    split <;> split <;> omega
  simp only [inner,diff,eq];rfl

end RCompress.Adler
