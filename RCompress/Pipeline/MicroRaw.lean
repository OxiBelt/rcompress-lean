import RCompress.Pipeline.MicroOuter

namespace RCompress.Brotli.Micro
open Wire Rolling

def room (q : Nat) (b : Bank) (n : Nat) (bs : Bits) :=
  min (q-b.tape.out.size) (min n (bs.length/8))

def raw (k q : Nat) (e : Environment) (b : Bank) (f : Bool) (n : Nat) (bs : Bits) : Signal :=
  let m := room q b n bs
  if m = 0 then existing q (Quota.event k q (.payload e b f (.raw n)) bs)
  else
    match (alignedLiteral (8-bs.length%8) m).run bs with
    | none => .bad
    | some (xs,r) =>
      kick q (.outer (.payload e (b.add xs) f (.raw (n-m)))) r

variable {q k n : Nat} {e : Environment} {f : Bool} {b : Bank}
  {sent : Bytes} {h : History} {bs : Bits}

theorem shortens (fit : (Raw.pending true e h f n).demand ≤ k)
    {xs : Bytes} {pad : Bits} (small : pad.length < 8) (clean : Raw.valid pad)
    {m : Nat} (part : m ≤ n) (haveBytes : m ≤ xs.length) :
    Future k (.outer (Raw.pending true e h f n)) (Raw.form pad xs) =
    Future k (.outer (Raw.pending true e (h.put (xs.take m)) f (n-m))) (unpack (xs.drop m)) := by
  have size : (xs.take m).length = m := List.length_take.trans (Nat.min_eq_left haveBytes)
  funext input
  have transfer := Raw.resume fit small clean
    (Nat.le_trans (Nat.le_of_eq size) part) (xs.drop m ++ input)
  rw [size] at transfer
  simp only [Raw.future,Resume.Cursor.feed,Raw.form,List.nil_append,unpack_append] at transfer
  have front : pad ++ unpack xs ++ unpack input =
      pad ++ unpack (xs.take m) ++ (unpack (xs.drop m) ++ unpack input) := by
    rw [List.append_assoc,List.append_assoc,← List.append_assoc (unpack (xs.take m)),
      ← unpack_append (xs.take m) (xs.drop m),List.take_append_drop]
  simp only [Future,result,Raw.form,front]
  exact transfer

theorem raw_ok (ok : b.Valid (capacity e) sent h) (safe : (Raw.pending true e h f n).demand ≤ k)
    (q : Nat) (bs : Bits) :
    Correct k q sent (Future k (.outer (Raw.pending true e h f n)) bs)
      (score k (.outer (.payload e b f (.raw n))) bs) (raw k q e b f n bs) := by
  let m := room q b n bs
  have range : m ≤ n ∧ 8*m ≤ bs.length := by unfold m room;omega
  simp only [raw]
  split
  next zero => exact existing_ok (.payload ok) safe _ _
  next nz =>
    have positive : 0 < m := Nat.pos_of_ne_zero nz
    obtain ⟨short,shape⟩ := Raw.split_ok bs
    generalize a : (Raw.split bs).1 = pad at short shape
    generalize z : (Raw.split bs).2 = xs at shape
    have count : bs.length = pad.length + 8*xs.length := by
      rw [shape,Raw.form,List.length_append,unpack_length]
    have yes : m ≤ xs.length := by omega
    have seen : (alignedLiteral (8-bs.length%8) m).run bs =
        if Raw.valid pad ∧ m ≤ xs.length then some (xs.take m,unpack (xs.drop m)) else none := by
      rw [shape];exact Raw.aligned m xs short
    rw [seen]
    by_cases clean : Raw.valid pad
    · rw [ite_eq_left ⟨clean,yes⟩]
      dsimp only
      have le : (xs.take m).length = m := List.length_take.trans (Nat.min_eq_left yes)
      have bound : (Raw.pending true e (h.put (xs.take m)) f (n-m)).demand ≤ k := by
        simp [Raw.pending,Raw.rawKind,Resume.Stage.demand,Header.size,History.put,le] at safe ⊢
        omega
      refine proceed (.outer (.payload (ok.add _)) bound) ?_ ?_ _
      · rw [shape];exact shortens safe short clean range.1 yes
      · have cap := safe
        simp only [Raw.pending,Raw.rawKind,↓reduceIte,Resume.Stage.demand,Header.size] at cap
        apply Prod.Lex.left
        simp [Node.stored,State.stored,ok.size,(ok.add (xs.take m)).size,History.put,le];omega
    · rw [ite_eq_right (by simp [clean] : ¬(Raw.valid pad ∧ m ≤ xs.length))]
      intro input
      rw [shape];exact Raw.invalid safe short xs input clean

end RCompress.Brotli.Micro
