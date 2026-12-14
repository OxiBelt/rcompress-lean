import RCompress.Cost.GuardSafe

namespace RCompress.Deflate.Screen.Residual
open LZ

/-- Two literal classes and one copy class per fixed-code residue. -/
def letter (j : Fin 10) : Token :=
  if j.val = 0 then .lit 0 else if j.val = 1 then .lit 255
  else .copy (offset (j.val-2)) 3

def digit : Token → Fin 10
  | .lit x => if x.toNat < 144 then 0 else 1
  | .copy d n => ⟨2+(cost (.copy d n)+4)%8,by omega⟩

theorem letters (j : Fin 10) : Local (letter j) := by
  rw [letter]
  split
  next => trivial
  next =>
    split
    next => trivial
    next =>
      have h := representative (e := j.val-2) (by omega)
      exact ⟨h.1,h.2.1,rfl⟩

theorem reduce (s : Meter) (t : Token) : s.add (letter (digit t)) = s.add t := by
  rw [Meter.add,Meter.add,cost_eq]
  cases t with
  | lit x =>
    have hi := x.toNat_lt
    rw [digit]
    split
    next small =>
      rw [show letter 0 = .lit 0 by rfl]
      simp only [fee,fixedPrice,symbolWidth,small,↓reduceIte];rfl
    next large =>
      rw [show letter 1 = .lit 255 by rfl]
      simp only [fee,fixedPrice,symbolWidth,large,hi,↓reduceIte];rfl
  | copy d n =>
    let i := (fixedPrice (.copy d n)+4)%8
    have eq : letter (digit (.copy d n)) = .copy (offset i) 3 := by
      simp only [letter,digit,cost_eq]
      rw [ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]
    have ord := (representative (e := i) (by unfold i;omega)).2.2
    rw [eq,ord]
    simp [fee,i];omega

def canonical (ts : List Token) := ts.map (fun t => letter (digit t))

theorem rewrite (s : Meter) (ts : List Token) : consume s (canonical ts) = consume s ts := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    change consume (s.add (letter (digit t))) (canonical ts) = consume (s.add t) ts
    rw [reduce,ih]

theorem localWords (ts : List Token) : ∀ t ∈ canonical ts, Local t := by
  intro t mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact letters _

theorem exactLocal {s t : Meter} (a : Form s) (b : Form t) :
    (∀ ts, (∀ x ∈ ts, Local x) → ∀ p, reply (consume s ts) p = reply (consume t ts) p) ↔
      key s = key t := by
  refine ⟨fun h => (exact a b).mp ?_,fun eq ts _ p => sound a b eq ts p⟩
  intro ts p
  simpa only [rewrite] using h (canonical ts) (localWords ts) p

end RCompress.Deflate.Screen.Residual
