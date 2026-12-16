import RCompress.Formats.Brotli.Scalars.ScalarCensus

namespace RCompress.Brotli.Scalars

def wire (every : Bool) (p : Parameter) (xs : Bytes) := applyUnits (.shift p.val) every xs
def packed (p q : Parameter) : Parameter := ⟨(p.val+q.val)%65536,Nat.mod_lt _ (by decide)⟩

theorem twice (every : Bool) (p q : Parameter) (xs : Bytes) :
    wire every q (wire every p xs) = applyShift every (displacement p+displacement q) xs := by
  simp only [wire,refines,compose]

theorem fold16 {every : Bool} {xs : Bytes} (small : period every xs ∣ 65536) (p q : Parameter) :
    wire every q (wire every p xs) = wire every (packed p q) xs := by
  rw [twice,wire,refines,whole]
  have eq : (displacement p+displacement q)%65536 = displacement (packed p q)%65536 := by
    rw [Nat.add_mod,pulse,pulse,pulse];rfl
  rw [← Nat.mod_mod_of_dvd (displacement p+displacement q) small,eq,Nat.mod_mod_of_dvd _ small]

namespace Extreme

def zero21 : Bytes := [240,0,0,0]
def negative : Parameter := 32768
def shifted := wire true negative zero21

theorem notClosed :
    wire true negative shifted ≠ wire true (packed negative negative) zero21 ∧
    inferShift true zero21 (wire true negative shifted) = none := by decide +kernel

theorem noInverse : ¬ ∃ p : Parameter, wire true p shifted = zero21 :=
  (failure ..).mp (by decide +kernel)

theorem twoStep : wire true 1 (wire true 32767 shifted) = zero21 := by decide +kernel

end Extreme

end RCompress.Brotli.Scalars
