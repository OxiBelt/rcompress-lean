import RCompress.Algorithms.OffsetPrice
import RCompress.Formats.Zstd.Rewrite

/-!
Optimize actual default-table offset bits, preserving all match and
literal lengths and the terminal repeat state. A separate final price
accounts for the missing entropy-state update.
-/
namespace RCompress.Zstd.Seq
open DP

def weighted (row : Row) : List Request → Row
  | [] => row
  | q :: qs =>
    let price := if qs = [] then Nat.log2 else firstPrice
    weighted (advance price row q) qs

theorem weighted_bound (row : Row) (qs : List Request) (ok : Coherent row) :
    Coherent (weighted row qs) := by
  induction qs generalizing row with
  | nil => exact ok
  | cons _ _ ih => exact ih _ (advance_coherent ..)

variable {r s t : Repeats} {row : Row} {x : Label} {ds : List Request} {vs : List Nat}

theorem weighted_cover (path : Realizes r ds vs t) (ok : Coherent row)
    (mem : x ∈ row.labels) (eq : x.state = r) :
    ∃ y ∈ (weighted row ds).labels, y.state = t ∧ y.cost ≤ x.cost + offsetPrice vs := by
  induction path generalizing row x with
  | nil => exact ⟨x,mem,eq,Nat.le_refl _⟩
  | @cons r s t q qs v vs step hit tail ih =>
    rw [← eq] at step
    let price := if qs = [] then Nat.log2 else firstPrice
    obtain ⟨y,hy,e,le⟩ := advance_cover (price := price) ok mem step hit
    obtain ⟨z,hz,last,cost⟩ := ih (advance_coherent ..) hy e
    refine ⟨z,hz,last,?_⟩
    have nil : (vs = []) = (qs = []) := by
      rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,tail.length]
    simp only [offsetPrice,nil]
    by_cases zero : qs = []
    · simp [price,zero] at le ⊢
      omega
    · simp [price,zero] at le ⊢
      omega

theorem offsetLast (vs : List Nat) (x : Nat) :
    offsetPrice (vs ++ [x]) = (vs.map firstPrice).sum + x.log2 := by
  induction vs with
  | nil => simp [offsetPrice]
  | cons _ _ ih => simp [offsetPrice,ih,Nat.add_assoc]

theorem weighted_valid {pre : List Request}
    (valid : ∀ x ∈ row.labels, Valid firstPrice r pre x)
    (ne : ds ≠ []) (mem : x ∈ (weighted row ds).labels) :
    Realizes r (pre ++ ds) x.rev.reverse x.state ∧ x.cost = offsetPrice x.rev.reverse := by
  induction ds generalizing pre row with
  | nil => contradiction
  | cons q qs ih =>
    by_cases e : qs = []
    · subst qs
      simp only [weighted,↓reduceIte] at mem
      obtain ⟨z,hz,edge⟩ := List.mem_flatMap.mp (advance_sub mem).1
      obtain ⟨⟨v,s⟩,alias,rfl⟩ := List.mem_map.mp edge
      obtain ⟨tr,hit⟩ := alias_iff.mp alias
      obtain ⟨path,cost⟩ := valid z hz
      simp only [extend,List.reverse_cons,offsetLast,cost,and_true]
      exact path.append (.cons tr hit (.nil _))
    · rw [weighted,ite_eq_right e] at mem
      have h := ih (pre := pre ++ [q]) (row := advance firstPrice row q)
        (fun _ hx => advance_valid valid hx) e mem
      simpa using h

def bestValues (r : Repeats) (ds : List Request) (t : Repeats) : Option (List Nat) :=
  (select (weighted (start r) ds).labels t).map fun x => x.rev.reverse

theorem bestValues_exact (path : Realizes r ds vs t) :
    ∃ ys, bestValues r ds t = some ys ∧ Realizes r ds ys t ∧
      ∀ zs, Realizes r ds zs t → offsetPrice ys ≤ offsetPrice zs := by
  by_cases e : ds = []
  · subst ds
    cases path
    refine ⟨[],?_,.nil _,fun zs _ => Nat.zero_le _⟩
    simp [bestValues,weighted,start,select]
  have init : (⟨r,0,[]⟩ : Label) ∈ (start r).labels := List.mem_cons_self ..
  obtain ⟨x,hx,state,_⟩ := weighted_cover path (start_coherent r) init rfl
  obtain ⟨y,hy,_⟩ := select_cover hx
  rw [state] at hy
  obtain ⟨mem,last⟩ := select_mem hy
  have valid : ∀ x ∈ (start r).labels, Valid firstPrice r [] x := by
    intro x m
    simp [start] at m
    subst x
    exact ⟨.nil _,rfl⟩
  obtain ⟨good,cost⟩ := weighted_valid valid e mem
  rw [last,List.nil_append] at good
  refine ⟨_,by rw [bestValues,hy]; rfl,good,?_⟩
  intro zs candidate
  obtain ⟨x,hx,state,le⟩ := weighted_cover candidate (start_coherent r) init rfl
  obtain ⟨w,hw,bound⟩ := select_cover hx
  rw [state,hy] at hw
  cases hw
  rw [← cost]
  exact Nat.le_trans bound (by simpa using le)

def rewrite (r : Repeats) (qs : List Sequence) : Option (List Sequence) := do
  let (ds,t) ← requests r qs
  let vs ← bestValues r ds t
  return retag qs vs

theorem without_retag (qs : List Sequence) (vs : List Nat) (len : vs.length = qs.length) :
    withoutOffsets (retag qs vs) = withoutOffsets qs := by
  induction qs generalizing vs with
  | nil => cases vs <;> simp_all [retag,withoutOffsets]
  | cons q qs ih =>
    cases vs with
    | nil => simp at len
    | cons v vs => exact congrArg ((q.literals,q.length) :: ·) (ih vs (Nat.succ.inj len))

/-- Compare any two successful encodings, including byte alignment and
    the reverse stream end marker. Neither header nor table changes. -/
theorem rewrite_min {c : Context} {h pool out : Bytes} {qs : List Sequence}
    (ok : Executes c r h pool qs out t) :
    ∃ trace alt, requests r qs = some (trace,t) ∧ rewrite r qs = some alt ∧
      Executes c r h pool alt out t ∧ withoutOffsets alt = withoutOffsets qs ∧
      ∀ zs, Realizes r trace zs t → ∀ xs ys,
        encodePayload defaults alt = some xs → encodePayload defaults (retag qs zs) = some ys →
        xs.length ≤ ys.length := by
  obtain ⟨trace,erase,path⟩ := ok.erase
  obtain ⟨vs,choice,real,best⟩ := bestValues_exact path
  have len : vs.length = qs.length := by rw [real.length,←path.length,List.length_map]
  refine ⟨trace,retag qs vs,erase,by simp [rewrite,erase,choice],
    ok.retag erase real,without_retag _ _ len,?_⟩
  intro zs candidate xs ys left right
  have len' : zs.length = qs.length := by rw [candidate.length,←path.length,List.length_map]
  refine payload_mono ?_ left right ?_
  · rw [without_retag _ _ len, without_retag _ _ len']
  · rw [offsets_retag _ _ len, offsets_retag _ _ len']
    exact best zs candidate

theorem retag_self (qs : List Sequence) : retag qs (qs.map Sequence.offset) = qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => exact congrArg (q :: ·) ih

theorem defaultable_execution {c : Context} {h pool out : Bytes} {qs : List Sequence}
    (win : c.window ≤ 2^29 - 4) (dict : c.dictionary = [])
    (ok : Executes c r h pool qs out t) : ∀ q ∈ qs, Defaultable q := by
  induction ok with
  | last => simp
  | @next _ h a _ q _ _ _ s _ size len step allowed _ copy _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | later
    · have avail := copy.2.1
      rw [dict,List.nil_append,List.length_append,len] at avail
      have reach : s.first ≤ c.window := by
        unfold Context.allowed at allowed
        cases e : c.rule <;> simp [e,avail] at allowed <;> omega
      have := step.values
      exact ⟨size,this.1,by omega⟩
    · exact ih x later

/-- A total wire guarantee in a dictionary-free default-table profile.
    Byte size includes initial states, the end marker and final padding. -/
theorem rewrite_wire {c : Context} {h pool out : Bytes} {qs : List Sequence}
    (win : c.window ≤ 2^29 - 4) (dict : c.dictionary = [])
    (ok : Executes c r h pool qs out t) (nonempty : qs ≠ []) :
    ∃ alt xs ys, rewrite r qs = some alt ∧ Executes c r h pool alt out t ∧
      encodePayload defaults alt = some xs ∧ encodePayload defaults qs = some ys ∧
      decodePayload defaults qs.length xs = some alt ∧ xs.length ≤ ys.length := by
  obtain ⟨trace,alt,req,rew,valid,same,min⟩ := rewrite_min ok
  have lengths : alt.length = qs.length := by
    simpa [withoutOffsets] using congrArg List.length same
  have ne : alt ≠ [] := by
    intro e
    rw [e] at lengths
    exact nonempty (List.length_eq_zero_iff.mp lengths.symm)
  obtain ⟨xs,left,read⟩ := default_roundtrip ne (defaultable_execution win dict valid)
  obtain ⟨ys,right,_⟩ := default_roundtrip nonempty (defaultable_execution win dict ok)
  obtain ⟨_,req',path⟩ := ok.erase
  rw [req] at req'
  cases req'
  rw [lengths] at read
  exact ⟨alt,xs,ys,rew,valid,left,right,read,
    min _ path _ _ left (by rw [retag_self]; exact right)⟩

end RCompress.Zstd.Seq
