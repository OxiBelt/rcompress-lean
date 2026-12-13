import RCompress.Spec.AuxLayout

namespace RCompress.Brotli.Run.Aux
open PrefixCode Wire

def one (sym : Nat) : Prices := fun i => if i = sym then some 0 else none

theorem one_known (sym : Nat) : Known (.single sym) (one sym) := by
  intro i k
  by_cases same : i = sym
  · simp [same,one,Code.Active,Code.word,eq_comm]
  · simp [same,one,Code.Active,Ne.symm same]

def bypass (i : Nat) :=
  let j := clOrder.idxOf i
  if 3 ≤ j then 3 else if j = 2 then 2 else 0

def oneFields (i : Nat) :=
  (clOrder.drop (bypass i)).map fun w => if w = i then 3 else 0

def only (bs : List Piece) (i : Nat) : Option Offer := do
  let n ← total (one i) bs
  return ⟨bypass i,oneFields i,2+2*(18-bypass i)+n⟩

def singletons (bs : List Piece) := (List.range 18).filterMap (only bs)

variable {i k s n : Nat} {bs : List Piece} {o : Offer} {es : List Nat}

theorem bypass_ok (i : Nat) : bypass i ∈ skips := by
  unfold bypass;dsimp only;split
  · decide
  · split <;> decide

theorem bypass_high (valid : s ∈ skips) (hit : s ≤ clOrder.idxOf i) : s ≤ bypass i := by
  simp [skips] at valid
  unfold bypass;dsimp only;split
  · omega
  · split <;> omega

theorem one_live (fit : i < 18) :
    live (placeLengths (List.replicate (bypass i) 0 ++ oneFields i)) = [i] ∧
    area (oneFields i) = 4 ∧ (fields (oneFields i)).length = 2*(18-bypass i) := by
  have checked : (List.range 18).all (fun j =>
      live (placeLengths (List.replicate (bypass j) 0 ++ oneFields j)) == [j] &&
      area (oneFields j) == 4 &&
      (fields (oneFields j)).length == 2*(18-bypass j)) = true := by decide +kernel
  have result := List.all_eq_true.mp checked _ (List.mem_range.mpr fit)
  simpa [and_assoc] using result

theorem one_read (fit : i < 18) :
    buildCL (bypass i) (oneFields i) = some (.single i) ∧
    (lengthCode (bypass i)).run (fields (oneFields i)) = some (.single i,[]) := by
  have len : (oneFields i).length = 18-bypass i := by
    rw [oneFields,List.length_map,List.length_drop,order_facts.1]
  have bounds : Small (oneFields i) := by
    intro d mem
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp mem
    split <;> decide
  obtain ⟨liveEq,amount,_⟩ := one_live fit
  have letters := read_fields (k := 32) (Nat.le_of_eq len) bounds (.inr ⟨by omega,len⟩) []
  rw [List.append_nil] at letters
  have built : buildCL (bypass i) (oneFields i) = some (.single i) := by
    have all : bypass i + (oneFields i).length = 18 := by
      have := skip_size (bypass_ok i);omega
    unfold buildCL
    dsimp only
    rw [live] at liveEq
    simp only [liveEq,all,↓reduceIte]
  refine ⟨built,?_⟩
  rw [lengthCode,Grammar.run_bind,letters,Option.bind_some]
  simp [Grammar.requireSome,built,Grammar.run_pure]

theorem single_inv (ok : buildCL s es = some (.single i)) :
    s+es.length = 18 ∧ i < 18 ∧ s ≤ clOrder.idxOf i := by
  let ds := List.replicate s 0 ++ es
  let ws := placeLengths ds
  unfold buildCL at ok
  dsimp only at ok
  split at ok
  next a eq =>
    split at ok
    next all =>
      cases ok
      obtain ⟨_,low,pos⟩ := one_mass (ws := ws) (by simp [ws,placeLengths]) eq
      refine ⟨all,low,?_⟩
      by_cases lt : clOrder.idxOf i < s
      · unfold ws at pos
        rw [width,placeLengths,List.getElem?_map,List.getElem?_range low] at pos
        have empty : ds[clOrder.idxOf i]? = some 0 := by
          rw [show ds = List.replicate s 0 ++ es by rfl,List.getElem?_append_left (by simpa using lt)]
          exact List.getElem?_replicate_of_lt lt
        simp [empty] at pos
      · omega
    next => contradiction
  next =>
    obtain ⟨_,_,bad⟩ := complete_inv ok
    contradiction

theorem single_win (mode : s ∈ skips) (built : buildCL s es = some (.single i))
    (quoted : total (one i) bs = some n) :
    ∃ y ∈ singletons bs, y.price ≤ 2+(fields es).length+n := by
  obtain ⟨len,fit,small⟩ := single_inv built
  have := bypass_high mode small
  have := (fields_cost es).1
  exact ⟨⟨bypass i,oneFields i,2+2*(18-bypass i)+n⟩,List.mem_filterMap.mpr ⟨i,List.mem_range.mpr fit,by simp [only,quoted]⟩,
    by dsimp only;omega⟩

end RCompress.Brotli.Run.Aux
