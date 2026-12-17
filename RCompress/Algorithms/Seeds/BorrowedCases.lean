import RCompress.Algorithms.Seeds.BorrowedPackets

import RCompress.Algorithms.Credit.SpanValid

namespace RCompress.LZ.Seed

variable {e : Tape.Engine} {p : Limits} {r last : Ring} {h : Bytes}
  {chunks : List (List Token)} {ys : List Bytes} {k left : Nat}

def sizes (chunks : List (List Token)) := chunks.map (fun ts => (Credit.bill ts).size)

theorem packetFacts (cap : Capable e) (ok : r.Growing p.window h)
    (success : segments e p r k chunks = .ok (ys,last,left)) :
    ys.map List.length = sizes chunks ∧
    last.Growing p.window (h++ys.flatten) ∧ left+ys.flatten.length = k := by
  induction chunks generalizing ys h r k with
  | nil =>
    rw [segments] at success
    cases success
    simp [sizes,ok]
  | cons ts chunks ih =>
    rw [segments] at success
    cases run : Tape.run e p (startTape r) k ts with
    | error => simp [run] at success
    | ok z =>
      obtain ⟨t,next⟩ := z
      obtain ⟨x,valid,le,rfl,rfl⟩ := (exactRun (beginOK ok) cap).mp run
      rw [run] at success
      dsimp only at success
      cases later : segments e p (((startTape r).append x).drain p.window).base
          (k-x.length) chunks with
      | error => simp [later] at success
      | ok z =>
        obtain ⟨zs,u,j⟩ := z
        rw [later] at success
        cases success
        obtain ⟨shape,live,credit⟩ := ih (keep ok x).1 later
        simp only [sizes] at shape
        simp only [sizes,List.map_cons,startTape,Tape.append,Array.empty_append,
          List.toList_toArray,List.flatten_cons,List.length_append,Credit.count valid,shape]
        rw [List.append_assoc] at live
        exact ⟨trivial,live,by omega⟩

theorem within {b : Nat} (cap : Capable e) (ok : r.Growing p.window h)
    (success : segments e p r k chunks = .ok (ys,last,left))
    (small : ∀ m ∈ sizes chunks, m ≤ b) :
    (∀ x ∈ ys, x.length ≤ b) ∧ last.cells.size = min p.window (h.length+k-left) := by
  obtain ⟨shape,live,credit⟩ := packetFacts cap ok success
  rw [← shape] at small
  exact ⟨fun _ mem => small _ (List.mem_map_of_mem mem),by
    rw [live.1.capacity,List.length_append]
    congr 1
    omega⟩

end RCompress.LZ.Seed
