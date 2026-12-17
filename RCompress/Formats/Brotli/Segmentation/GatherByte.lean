import RCompress.Formats.Brotli.Segmentation.OwnedRewrite

namespace RCompress.Brotli.Segment

namespace Lane

def anchor (marks : Array Bool) (i : Nat) :=
  find (fun j => marks[j]?.getD false) i

def fragment (op : Rewrite) (xs : Array UInt8) (j : Nat) :=
  let k := op.unit (xs[j]?.getD 0)
  (xs.extract j (j+k)).toList

def atByte (op : Rewrite) (every : Bool) (xs : Array UInt8) (marks : Array Bool) (i : Nat) :=
  let j := anchor marks i
  let p := fragment op xs j
  (emit op every (decide (j = 0)) p)[i-j]?

theorem anchor_eq (marks : List Bool) (i : Nat) :
    anchor marks.toArray i = owner marks i := by simp [anchor,owner]

theorem source (op : Rewrite) (xs : Bytes) (j : Nat) :
    fragment op xs.toArray j = (xs.drop j).take (amount op (xs.drop j)) := by
  simp [fragment,List.extract_eq_take_drop,
    amount,List.headD_eq_head?_getD,List.head?_drop]

theorem gather (op : Rewrite) (every : Bool) {xs : Bytes} {i : Nat} (live : i < xs.length) :
    atByte op every xs.toArray (flags op 0 xs).toArray i =
      (applyUnits op every xs)[i]? := by
  obtain ⟨pre,p,r,eq,ok,own,_,value⟩ := describes op every true xs i live
  have cut : fragment op xs.toArray pre.length = p := by
    rw [source,eq,List.drop_left]
    exact ok.slice.1
  simp only [atByte,anchor_eq,nearest own,cut]
  simp only [walk,Bool.true_or,↓reduceIte,Bool.true_and] at value
  exact value.symm

theorem radius (op : Rewrite) {xs : Bytes} {i : Nat} (live : i < xs.length) :
    let j := anchor (flags op 0 xs).toArray i
    let p := fragment op xs.toArray j
    j ≤ i ∧ i < j+p.length ∧ p.length ≤ 4 ∧ j+p.length ≤ xs.length ∧
      (∀ k, j ≤ k → k < j+p.length → k ≤ i+3 ∧ i ≤ k+3) := by
  have h := span op xs i live
  simp only [anchor_eq,source,List.length_take,List.length_drop]
  dsimp only at h
  refine ⟨h.1,by omega,by omega,by omega,?_⟩
  intro k lo hi
  omega

theorem safe (op : Rewrite) (every : Bool) {xs : Bytes} {i : Nat} (live : i < xs.length) :
    (atByte op every xs.toArray (flags op 0 xs).toArray i).isSome = true := by
  rw [gather op every live,List.getElem?_eq_getElem (by rw [units_length];exact live)]
  rfl

end Lane

end RCompress.Brotli.Segment
