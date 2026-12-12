import RCompress.Formats.Brotli.Binary

namespace RCompress.Brotli.Duo
open Wire Uniform

/-- Two uses of a prefix code. Equal symbols use a singleton and
    otherwise both codes are one bit long in numerical order. -/
def head (limit a b : Nat) := if a = b then leaf limit a else Binary.header limit a b
def left (a b : Nat) : Bits := if a = b then [] else [decide (b < a)]
def right (a b : Nat) : Bits := if a = b then [] else [decide (a < b)]

def Reads (limit a b : Nat) (c : Code) :=
  (∀ r, (prefixCode limit).run (head limit a b ++ r) = some (c,r)) ∧
  (∀ r, c.symbol.run (left a b ++ r) = some (a,r)) ∧
  (∀ r, c.symbol.run (right a b ++ r) = some (b,r))

theorem exists_code {limit a b : Nat} (x : a < limit) (y : b < limit) :
    ∃ c, Reads limit a b c := by
  by_cases same : a = b
  · subst b
    exact ⟨.single a,by simpa [head] using leaf_read x,by simp [left,Code.symbol],
      by simp [right,Code.symbol]⟩
  · exact ⟨Binary.book same x y,by simpa only [head,same,↓reduceIte] using Binary.read same x y,
      by simpa only [left,same,↓reduceIte,List.singleton_append] using Binary.first same x y,
      by simpa only [right,same,↓reduceIte,List.singleton_append] using Binary.second same x y⟩

theorem size (limit a b : Nat) :
    (head limit a b).length + (left a b).length + (right a b).length =
      4 + alphabetBits limit + if a = b then 0 else 2 + alphabetBits limit := by
  simp only [head,left,right]
  by_cases eq : a = b <;> simp [eq,leaf_length,Binary.header_size] <;> omega

def controls (literal : UInt8) (a b u v : Nat) :=
  Uniform.controls false ++ (leaf 256 literal.toNat ++ (head 704 a b ++ head 64 u v))

def tables (literal : UInt8) (cmd dist : Code) :=
  three false (.single literal.toNat) cmd dist

theorem accepted (literal : UInt8) {a b u v : Nat} {cmd dist : Code}
    (one : Reads 704 a b cmd) (two : Reads 64 u v dist) :
    (coding false).accepts ({},tables literal cmd dist) (controls literal a b u v) := by
  apply accept_of_run
  rw [controls,first13,leaf_read literal.toNat_lt]
  have endEq := two.1 []
  rw [List.append_nil] at endEq
  simp only [Option.bind_eq_bind,Option.bind_some,one.1]
  change (Option.bind ((prefixCode 64).run _) _) = _
  rw [endEq]
  rfl

def payload (a b u v : Nat) (s t x y : Bits) :=
  left a b ++ (s ++ (left u v ++ (x ++ (right a b ++ (t ++ (right u v ++ y))))))

theorem wire_size (l : UInt8) (a b u v : Nat) (s t x y : Bits) :
    (controls l a b u v ++ payload a b u v s t x y).length =
    49 + (if a = b then 0 else 12) + (if u = v then 0 else 8) +
      s.length + t.length + x.length + y.length := by
  have command := size 704 a b
  have dist := size 64 u v
  have first : (Uniform.controls false).length = 13 := rfl
  rw [show alphabetBits 704 = 10 by rfl] at command
  rw [show alphabetBits 64 = 6 by rfl] at dist
  rw [show 2+10 = 12 by rfl] at command
  rw [show 2+6 = 8 by rfl] at dist
  simp only [controls,payload,List.length_append,first,leaf_length,show alphabetBits 256 = 8 by rfl]
  omega

end RCompress.Brotli.Duo
