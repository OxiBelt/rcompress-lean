import RCompress.Formats.Zstd.FSE.Layout
import RCompress.Formats.Zstd.Reverse

/-!
Two alternating FSE states encode Huffman weights. On the first
insufficient update, the current symbol and the other state's current
symbol are the final two outputs. Zero-bit transitions can still run
after all physical bits have been consumed. Bound the output independently.
-/
namespace RCompress.Zstd.Huffman
open Wire FSE

inductive Dual (t : Table) : Nat → Nat → Bits → List Nat → Prop where
  | final {i j : Nat} {c d : Cell} {bits : Bits} :
    t.cells[i]? = some c → t.cells[j]? = some d → bits.length < c.interval.width →
    Dual t i j bits [c.symbol,d.symbol]
  | next {i j k x a bits ws} : t.Edge i x k a → Dual t j k bits ws →
    Dual t i j (a ++ bits) (x :: ws)

def decodeDual (t : Table) (i j : Nat) : Nat → Bits → Option (List Nat)
  | 0, _ | 1, _ => none
  | fuel+2, bs => do
    let c ← t.cells[i]?
    if bs.length < c.interval.width then
      let d ← t.cells[j]?
      return [c.symbol,d.symbol]
    else
      let (x,y,r) ← t.step i bs
      let ws ← decodeDual t j y (fuel+1) r
      return x :: ws

variable {t : Table} {i j fuel : Nat} {bs : Bits} {ws : List Nat}

theorem dual_sound (ok : decodeDual t i j fuel bs = some ws) :
    Dual t i j bs ws ∧ ws.length ≤ fuel := by
  induction fuel generalizing i j bs ws with
  | zero => contradiction
  | succ n ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [decodeDual] at ok
      obtain ⟨c,h,e⟩ := Option.bind_eq_some_iff.mp ok
      split at e
      next last =>
        obtain ⟨d,z,done⟩ := Option.bind_eq_some_iff.mp e
        cases done
        exact ⟨.final h z last,by simp⟩
      next =>
        obtain ⟨⟨x,k,r⟩,tr,follow⟩ := Option.bind_eq_some_iff.mp e
        obtain ⟨tail,u,eq⟩ := Option.bind_eq_some_iff.mp follow
        cases eq
        obtain ⟨_,edge,rfl⟩ := Table.step_exact.mp tr
        obtain ⟨next,bound⟩ := ih u
        exact ⟨.next edge next,Nat.succ_le_succ bound⟩

theorem Dual.nonempty (ok : Dual t i j bs ws) : 0 < ws.length := by cases ok <;> simp

theorem Dual.decode (ok : Dual t i j bs ws) (le : ws.length ≤ fuel) :
    decodeDual t i j fuel bs = some ws := by
  induction ok generalizing fuel with
  | final first second short =>
    cases fuel with
    | zero => simp at le
    | succ n =>
      cases n with
      | zero => simp at le
      | succ => simp [decodeDual,first,second,short]
  | @next i j k x a bits ws edge tail ih =>
    have pos := tail.nonempty
    rw [List.length_cons] at le
    have tr : t.step i (a ++ bits) = some (x,k,bits) := Table.step_exact.mpr ⟨a,edge,rfl⟩
    obtain ⟨band,cell,_,data⟩ := edge
    have len : a.length = band.width := by simpa using data.1
    cases fuel with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n =>
        have enough : ¬(a ++ bits).length < band.width := by rw [List.length_append]; omega
        simp only [decodeDual,cell,Option.bind_eq_bind,Option.bind_some,enough,↓reduceIte,
          tr,ih (fuel := n+1) (by omega),Option.pure_def]

def DuoPayload (t : Table) (ws : List Nat) (xs : Bytes) :=
  ws.length ≤ 255 ∧ ∃ i j a b rest,
    Prefix t.log i a ∧ Prefix t.log j b ∧ Dual t i j rest ws ∧
    xs = Reverse.finish (a ++ b ++ rest)

def readDuo (t : Table) (xs : Bytes) : Option (List Nat) := do
  let bits ← Reverse.read xs
  let (i,r) ← readHigh t.log bits
  let (j,tail) ← readHigh t.log r
  decodeDual t i j 255 tail

theorem duo_iff {xs : Bytes} : readDuo t xs = some ws ↔ DuoPayload t ws xs := by
  constructor
  · intro e
    obtain ⟨_,sentinel,h⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨⟨_,_⟩,first,h₂⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_,_⟩,second,got⟩ := Option.bind_eq_some_iff.mp h₂
    obtain ⟨_,a,rfl⟩ := (readHigh_exact ..).mp first
    obtain ⟨_,b,rfl⟩ := (readHigh_exact ..).mp second
    obtain ⟨ok,bound⟩ := dual_sound got
    exact ⟨bound,_,_,_,_,_,a,b,ok,by rw [List.append_assoc]; exact Reverse.read_iff.mp sentinel⟩
  · rintro ⟨bound,_,_,_,_,_,a,b,run,rfl⟩
    obtain ⟨l,rfl⟩ := prefix_iff.mp a
    obtain ⟨r,rfl⟩ := prefix_iff.mp b
    simp only [readDuo,Reverse.read_finish,List.append_assoc,readHigh_emit l,
      readHigh_emit r,Option.bind_eq_bind, Option.bind_some,run.decode bound]

end RCompress.Zstd.Huffman
