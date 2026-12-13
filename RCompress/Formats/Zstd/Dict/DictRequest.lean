import RCompress.Formats.Zstd.Dict.DictEcho

namespace RCompress.Zstd.Dict.Echo

/-- No source argument. The dictionary chooses the period. -/
def command (id n : Nat) := transmit id standard.tables .store (code n) false []

theorem same (id n : Nat) (xs : Bytes) :
    transmit id standard.tables .store (code n) false xs = command id n := by
  simp only [command,transmit,frame,suffix,Bool.false_eq_true,↓reduceIte]

variable {id n distance : Nat} {data wire : Bytes}

theorem available (lo : 3 ≤ n) (hi : n ≤ 131072) (id : Nat) :
    ∃ wire, command id n = some wire ∧ wire.length = overhead id n false := by
  obtain ⟨bytes,hit,len⟩ := ready lo hi
  rw [command,transmit,hit,Option.map_some]
  refine ⟨_,rfl,?_⟩
  rw [lengthOf,body,List.flatMap_singleton,Block.length]
  change 6+Dict.price id+(3+bytes.length)+4*Bool.toNat false = _
  rw [len,overhead];omega

theorem specific (ok : Ready id distance n data) (got : command id n = some wire)
    (r : WindowRule) (parts : List Bytes) (eq : parts.flatten = wire) (k : Nat) :
    recover r k ((context id distance data).emit compact) parts = some (target data distance n)
      ↔ n ≤ k := by
  have encoded : write r (context id distance data) compact standard.tables compact_ok =
      some ((context id distance data).emit compact) := by rw [write,ite_eq_left (legal ok _ _)]
  have tx := (same id n (target data distance n)).trans got
  rw [endToEnd compact_ok encoded (echo ok.position ok.inside ok.least ok.maximum id r)
    tx parts eq]
  exact (congrArg (· ≤ k) (LZ.periodic_length (h := data) (d := distance) (n := n))).to_iff

theorem validKey (b : UInt8) : Ready 43013 1 8 (List.replicate 8 b) :=
  ⟨by decide,by decide,by decide,by decide,by simp,by simp,by decide,by decide⟩

/-- An ID is a lookup key. Frame identity alone does not determine bytes. -/
theorem needsContent :
    ∃ wire, command 43013 8 = some wire ∧
      ∀ r, ∀ b : UInt8, recover r 8
        ((context 43013 1 (List.replicate 8 b)).emit compact) [wire] = some (List.replicate 8 b) := by
  obtain ⟨wire,got,_⟩ := available (by decide : 3 ≤ 8) (by decide) 43013
  refine ⟨wire,got,fun r b => ?_⟩
  have ok := (specific (validKey b) got r [wire] (by simp) 8).mpr (Nat.le_refl _)
  have exact : target (List.replicate 8 b) 1 8 = List.replicate 8 b := by
    rfl
  rw [exact] at ok
  exact ok

end RCompress.Zstd.Dict.Echo
