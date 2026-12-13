import RCompress.Pipeline.BatchReplay

namespace RCompress.LZ.Tape

structure Traffic where
  size : Nat := 0
  loads : Nat := 0
  copied : Nat := 0
  crossings : Nat := 0
  deriving BEq, Repr

def tick (c : Traffic) (t : Token) :=
  let hit := Tape.loads c.size t
  {size := c.size+t.size,loads := c.loads+hit,
   copied := c.copied + match t with | .lit _ => 0 | .copy _ n => n
   crossings := c.crossings+if 0 < hit ∧ hit < t.size then 1 else 0 : Traffic}

def account (ts : List Token) := ts.foldl tick {}

theorem counted (ts : List Token) :
    (account ts).size = output ts ∧ (account ts).loads = reads 0 ts ∧
    (account ts).loads ≤ (account ts).copied ∧ (account ts).copied ≤ (account ts).size := by
  have step (xs : List Token) (c : Traffic) (le : c.loads ≤ c.copied) (fit : c.copied ≤ c.size) :
      let out := xs.foldl tick c
      out.size = c.size + output xs ∧ out.loads = c.loads + reads c.size xs ∧
      out.loads ≤ out.copied ∧ out.copied ≤ out.size := by
    induction xs generalizing c with
    | nil => exact ⟨rfl,rfl,le,fit⟩
    | cons t ts ih =>
      have used : (tick c t).loads ≤ (tick c t).copied ∧
          (tick c t).copied ≤ (tick c t).size := by
        cases t <;> simp only [tick,Token.size,Tape.loads,headCount] <;> omega
      have eq := ih _ used.1 used.2
      rw [List.foldl_cons]
      simp only [reads,output,List.map_cons,List.sum_cons]
      simpa only [output,tick,Nat.add_assoc] using eq
  simpa [account] using step ts {} (Nat.le_refl _) (Nat.le_refl _)

theorem combined (limit w : Nat) (ts : List Token) :
    (account ts).loads ≤ ((packetsOf limit ts).map (fun a => (account a).loads)).sum ∧
    min w (account ts).size ≤ ((packetsOf limit ts).map (fun a => min w (account a).size)).sum := by
  have eq := packet_lower w (packetsOf limit ts)
  rw [packets_eq] at eq
  simp only [(counted _).1,(counted _).2.1]
  exact eq

end RCompress.LZ.Tape
