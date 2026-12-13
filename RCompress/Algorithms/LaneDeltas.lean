import RCompress.Cost.ExchangeClass

namespace RCompress.Zstd.Huffman.Exchange
open PrefixCode Literals

/-- Independent stream counters preserve four separate rounding points. -/
structure Lane where
  hits : Array Nat
  bits : Nat

def observe (b : Book) (xs : Bytes) : Lane :=
  let h := histogram b.widths.length (Training.events xs)
  ⟨h.toArray,PM.pathCost h b.widths⟩

def Lane.reprice (o : Lane) (i j u v : Nat) :=
  let a := o.hits[i]?.getD 0
  let b := o.hits[j]?.getD 0
  (o.bits + v*a + u*b - (u*a + v*b))/8 + 1

variable {b : Book} {xs : Bytes} {i j : Nat}

theorem counts (xs : Bytes) (valid : i < b.widths.length) :
    (observe b xs).hits[i]?.getD 0 = (Training.events xs).count i := by
  simp only [observe,List.getElem?_toArray]
  exact frequency _ valid

theorem one (h : Move b.widths i j) (live : Supported b.alphabet xs) :
    (observe b xs).reprice i j (width b.widths i) (width b.widths j) =
    streamSize (update b h) xs := by
  have available (x) (m : x ∈ Training.events xs) : x < b.widths.length := by
    obtain ⟨c,inXs,rfl⟩ := List.mem_map.mp m
    exact width_pos (live c inXs)
  have eq : (observe b xs).bits = bill b.widths (Training.events xs) :=
    histogram_price _ available
  rw [Lane.reprice,counts xs (width_pos h.left),counts xs (width_pos h.right),eq,
    streamSize,bodyBits,Training.bits]
  change _ = bill (swap b.widths i j) (Training.events xs) / 8 + 1
  have same := h.cost (Training.events xs)
  omega

structure Summary where
  widths : Array Nat
  jump : Nat
  lanes : List Lane

def summarize (b : Book) (xs : Bytes) : Summary :=
  if layout xs.length then
    ⟨b.widths.toArray,6,[observe b (lane xs 0),observe b (lane xs 1),
      observe b (lane xs 2),observe b (fourth xs)]⟩
  else ⟨b.widths.toArray,0,[observe b xs]⟩

def Summary.price (s : Summary) (i j : Nat) :=
  let u := s.widths[i]?.getD 0
  let v := s.widths[j]?.getD 0
  s.jump + (s.lanes.map (fun a => a.reprice i j u v)).sum

theorem reprice (h : Move b.widths i j) (live : Supported b.alphabet xs) :
    (summarize b xs).price i j = (packStreams (update b h) (layout xs.length) xs).length := by
  by_cases yes : layout xs.length = true
  · obtain ⟨a,c,d,e⟩ := (parts b xs).mp live
    simp only [Summary.price,summarize,yes,↓reduceIte,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,List.getElem?_toArray,four_size]
    have step {ys} (ok : Supported b.alphabet ys) :=
      show (observe b ys).reprice i j (b.widths[i]?.getD 0) (b.widths[j]?.getD 0) = _
        from one h ok
    rw [step a,step c,step d,step e]
    omega
  · have no := Bool.eq_false_iff.mpr yes
    simp only [Summary.price,summarize,no,Bool.false_eq_true,↓reduceIte,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,List.getElem?_toArray,one_size,Nat.zero_add,Nat.add_zero]
    exact one h live

end RCompress.Zstd.Huffman.Exchange
