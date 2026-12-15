import RCompress.Formats.Deflate.DSharpModel

namespace RCompress.Deflate.Describe.Pulse.Trial
open Box

abbrev Mask := List Nat

def survivors (q : Tariff) : Mask :=
  (alternatives.zipIdx.filter (fun (v,_) => digit v q == digit center q)).map Prod.snd

def classes : List Mask := ((List.finRange 8).flatMap fun d =>
  (List.finRange 8).map fun r => survivors (d,r)).eraseDups

theorem contains (q : Tariff) : survivors q ∈ classes := by
  obtain ⟨d,r⟩ := q
  exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr
    ⟨d,List.mem_finRange _,List.mem_map.mpr ⟨r,List.mem_finRange _,rfl⟩⟩)

theorem witness {q : Tariff} {i : Nat} (mem : i ∈ survivors q) :
    ∃ v, alternatives[i]? = some v ∧ digit v q = digit center q := by
  obtain ⟨⟨v,i⟩,valid,rfl⟩ := List.mem_map.mp mem
  obtain ⟨seen,same⟩ := List.mem_filter.mp valid
  exact ⟨_,List.mem_zipIdx_iff_getElem?.mp seen,beq_iff_eq.mp same⟩

end RCompress.Deflate.Describe.Pulse.Trial

namespace RCompress.Deflate.Describe.Pulse.Trial

def keep (xs m : Mask) := xs.filter (m.contains ·)

/-- Does every choice of at most k further masks leave a survivor? -/
def safe (xs : Mask) (k : Nat) : List Mask → Bool
  | [] => !xs.isEmpty
  | m::ms =>
    match k with
    | 0 => !xs.isEmpty
    | n+1 => safe xs (n+1) ms && safe (keep xs m) n ms

def Survives (xs : Mask) (chosen : List Mask) :=
  ∃ i ∈ xs, ∀ m ∈ chosen, i ∈ m

theorem survives {ms chosen : List Mask} {k : Nat} {xs : Mask}
    (covered : safe xs k ms = true) (subset : chosen ⊆ ms) (cap : chosen.length ≤ k) :
    Survives xs chosen := by
  induction ms generalizing chosen k xs with
  | nil =>
    have e : chosen = [] := by simpa using subset
    cases xs <;> simp [safe] at covered
    simp [Survives,e]
  | cons a ms ih =>
    cases k with
    | zero =>
      have e : chosen = [] := by simpa using cap
      cases xs <;> simp [safe] at covered
      simp [Survives,e]
    | succ k =>
      obtain ⟨skip,take⟩ := Bool.and_eq_true_iff.mp covered
      by_cases seen : a ∈ chosen
      · let rest := chosen.filter (· != a)
        have tail : rest ⊆ ms := by
          intro b mem
          obtain ⟨bmem,diff⟩ := List.mem_filter.mp mem
          exact (List.mem_cons.mp (subset bmem)).resolve_left (by simpa using diff)
        have shorter : rest.length < chosen.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨a,seen,by simp⟩
        obtain ⟨i,mem,valid⟩ := ih take tail (by omega)
        obtain ⟨old,hit⟩ := List.mem_filter.mp mem
        refine ⟨i,old,?_⟩
        intro m keep
        by_cases eq : m = a
        · subst m;simpa using hit
        · exact valid m (List.mem_filter.mpr ⟨keep,by simp [eq]⟩)
      · exact ih skip (fun b mem =>
          (List.mem_cons.mp (subset mem)).resolve_left (fun h => seen (h ▸ mem))) cap

end RCompress.Deflate.Describe.Pulse.Trial

namespace RCompress.Deflate.Describe.Pulse.Trial
open Box

theorem certificate : safe (List.range alternatives.length) 5 classes = true := by
  decide +kernel

theorem common (qs : List Tariff) (short : qs.length ≤ 5) :
    ∃ v ∈ alternatives, ∀ q ∈ qs, digit v q = digit center q := by
  have costs : (qs.map survivors).length ≤ 5 := by simpa using short
  have cover : qs.map survivors ⊆ classes := by
    intro m mem
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
    exact contains q
  obtain ⟨i,valid,agrees⟩ := survives certificate cover costs
  have ok := List.mem_range.mp valid
  refine ⟨alternatives[i],List.getElem_mem ok,?_⟩
  intro q mem
  obtain ⟨v,read,equal⟩ := witness (agrees _ (List.mem_map_of_mem mem))
  rw [List.getElem?_eq_getElem ok,Option.some.injEq] at read
  rw [read];exact equal

def questions (plan : Policy) : Nat → List Tariff
  | 0 => []
  | n+1 => plan (history plan center n) :: questions plan n

theorem length (p : Policy) (n : Nat) : (questions p n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [questions,List.length_cons,ih]

theorem adaptive (plan : Policy) (n : Nat) (short : n ≤ 5) :
    ∃ v ∈ alternatives, history plan v n = history plan center n := by
  obtain ⟨v,mem,agree⟩ := common (questions plan n) (by rw [length];exact short)
  refine ⟨v,mem,?_⟩
  clear short
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [questions,List.forall_mem_cons] at agree
    rw [history,history,ih agree.2,agree.1]

end RCompress.Deflate.Describe.Pulse.Trial

namespace RCompress.Deflate.Describe.Pulse.Trial
open Box RCompress.Deflate.Dynamic

def Domain (b : Books) := CountsOK b ∧ Legal .complete b.literals b.distances
def Answers (b c : Books) := ∀ p, Joint.total p (Joint.group (batches (Joint.input b)) 8) =
  Joint.total p (Joint.group (batches (Joint.input c)) 8)

def Identifies (plan : Policy) (n : Nat) := ∀ b c, Domain b → Domain c →
  history plan (view b) n = history plan (view c) n → Answers b c

theorem insufficient (plan : Policy) (n : Nat) (short : n ≤ 5) :
    ∃ a b, Realized center a ∧ (∃ v ∈ alternatives, Realized v b) ∧
      history plan (view a) n = history plan (view b) n ∧ ¬ Answers a b := by
  obtain ⟨v,mem,agree⟩ := adaptive plan n short
  obtain ⟨a,first⟩ := physical center (List.mem_cons_self ..)
  obtain ⟨b,second⟩ := physical v (List.mem_cons_of_mem _ mem)
  refine ⟨a,b,first,⟨v,mem,second⟩,by rw [first.2.1,second.2.1,agree],?_⟩
  intro same
  have eq : view a = view b := (Pulse.all (by decide : 0 < 8) (by decide)).mpr same
  rw [first.2.1,second.2.1] at eq
  exact (List.nodup_cons.mp distinct).1 (eq.symm ▸ mem)

def menu6 : List Tariff := [(7,4),(5,7),(4,7),(2,5),(2,7),(1,0)]
def strategy : Policy := fun history => menu6[history.length]?.getD (1,0)

theorem transcript (v : Bank) : history strategy v 6 = (menu6.map (digit v)).reverse := by
  rfl

theorem upper : Identifies strategy 6 := by
  intro a b left right equal
  rw [transcript,transcript,List.reverse_inj] at equal
  rw [Answers,← Pulse.all (by decide : 0 < 8) (by decide)]
  apply (bounded (Pulse.physical left.1 8) (Pulse.physical right.1 8)).mp
  intro q mem
  have shape : six = menu6.map (fun t => (t.1.val,t.2.val)) := rfl
  rw [shape] at mem
  obtain ⟨t,seen,rfl⟩ := List.mem_map.mp mem
  have hit : digit (view a) t = digit (view b) t := List.map_inj_left.mp equal _ seen
  change answer (view a) t = answer (view b) t
  cases h : answer (view a) t <;> cases i : answer (view b) t <;>
    simp [digit,h,i] at hit ⊢
  exact hit

theorem minimum (plan : Policy) (n : Nat) (works : Identifies plan n) : 6 ≤ n := by
  apply Nat.le_of_not_gt
  intro low
  obtain ⟨a,b,h,⟨_,_,j⟩,eq,no⟩ := insufficient plan n (by omega)
  obtain ⟨_,_,_,_,la,va,_⟩ := h
  obtain ⟨_,_,_,_,lb,vb,_⟩ := j
  exact no (works a b ⟨la,va⟩ ⟨lb,vb⟩ eq)

end RCompress.Deflate.Describe.Pulse.Trial
