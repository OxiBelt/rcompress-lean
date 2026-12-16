import RCompress.Formats.Zstd.Huffman.Reduction.VisibleIndex

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

def Binary (ws : List Nat) := ∀ x ∈ ws, x < 2

theorem sameMass (x y : Int) (ps qs : Distribution) {s : Nat} (hi : s < 2) :
    massAt (x::y::ps) s = massAt (x::y::qs) s := by
  have : s = 0 ∨ s = 1 := by omega
  rcases this with rfl|rfl <;> rfl

variable {d : Nat} {x y : Int} {ps qs : Distribution} {ws : List Nat} {body : Bytes}

theorem equalLog {log : Nat} (p q : Distribution) :
    (build log p).log = (build log q).log := rfl

attribute [local irreducible] build

theorem usable {m : Description} (v : m.Valid 6 12) {s : Nat}
    (p : 0 < massAt m.weights s) : (build m.log m.weights).Layout s :=
  description_layout v.emits p

theorem observed {m : Description} (v : m.Valid 6 12)
    (ok : DuoPayload (build m.log m.weights) ws body) :
    ∀ s ∈ ws, 0 < massAt m.weights s := by
  obtain ⟨_,_,_,_,_,_,_,_,dual,_⟩ := ok
  exact Sparse.observed (by have := v.1;omega) v.2.2.2.2.2 dual

theorem transfer (swap : Exchange d x y ps qs)
    (p : (Description.mk d (x::y::ps)).Valid 6 12)
    (q : (Description.mk d (x::y::qs)).Valid 6 12)
    (binary : Binary ws) (ok : DuoPayload (build d (x::y::ps)) ws body) :
    DuoPayload (build d (x::y::qs)) ws body := by
  refine preserve ok (u := build d (x::y::qs)) (equalLog _ _) ?_
  intro s mem
  have small := binary s mem
  have non : 0 < massAt (x::y::ps) s := observed p ok s mem
  have after : 0 < massAt (x::y::qs) s := by rw [← sameMass x y ps qs small];exact non
  exact equalCell (usable p non) (usable q after)
    (equalLog _ _) (swap.source small)

theorem equivalent (swap : Exchange d x y ps qs)
    (p : (Description.mk d (x::y::ps)).Valid 6 12)
    (q : (Description.mk d (x::y::qs)).Valid 6 12)
    (binary : Binary ws) :
    readDuo (build d (x::y::ps)) body = some ws ↔
      readDuo (build d (x::y::qs)) body = some ws := by
  rw [duo_iff,duo_iff]
  exact ⟨transfer swap p q binary,transfer swap.flip q p binary⟩

end RCompress.Zstd.Huffman.Reduction
