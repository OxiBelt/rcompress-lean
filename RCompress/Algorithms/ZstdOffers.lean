import RCompress.Spec.ZstdEntry

namespace RCompress.Zstd.BitPath
open LZ RCompress.Zstd.Quotient RCompress.Zstd.Seq

variable {g : Graph} {limit i p d e n : Nat} {ts : List Token} {x : Entry}
  {rows : Nat → List Entry}

theorem offset_mono (le : d ≤ e) :
    (d+3).log2 ≤ (e+3).log2 ∧ firstPrice (d+3) ≤ firstPrice (e+3) := by
  have log : (d+3).log2 ≤ (e+3).log2 := (Nat.le_log2 (by omega)).mpr
    (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))
  refine ⟨log,?_⟩
  by_cases same : (d+3).log2 = (e+3).log2
  · simp [firstPrice,same]
  · unfold firstPrice updateBits
    split <;> split <;> omega

theorem nearer (le : d ≤ e) (u : Label) (p n : Nat) :
    (u.push ⟨p,d+3,n⟩).le (u.push ⟨p,e+3,n⟩) := by
  have fee := (offset_mono le).2
  simp only [Label.le,Label.push,applySymbols,codes,extra,gap,FSE.penalty,
    Nat.lt_irrefl,↓reduceIte,firstPrice] at fee ⊢
  omega

theorem final_nearer (le : d ≤ e) (p n r : Nat) :
    (finalFee ⟨p,d+3,n⟩ r).le (finalFee ⟨p,e+3,n⟩ r) := by
  have := (offset_mono le).1
  simp only [Label.le,finalFee,applySymbols,codes,extra,gap,FSE.penalty,Nat.lt_irrefl,↓reduceIte]
  omega

def launch (g : Graph) (i p d n : Nat) : Entry :=
  ⟨finalFee ⟨p,d+3,n⟩ (g.input.size-(i+n)),[.copy d n],i+n⟩

def join (p d n : Nat) (x : Entry) : Entry :=
  ⟨x.label.push ⟨p,d+3,n⟩,.copy d n :: x.head,x.stop⟩

def atMatch (g : Graph) (rows : Nat → List Entry) (i p d n : Nat) :=
  launch g i p d n :: (rows (i+n)).map (join p d n)

theorem launch_eq (g : Graph) (i p d n : Nat) :
    (launch g i p d n).label = key p (.copy d n :: ending g (i+n)) := by
  rw [ending,key_last,remaining_length];rfl

theorem launch_valid (ready : Live g) (lo : p ≤ i) (hi : p ≤ limit)
    (ok : g.Allowed i (.copy d n)) : Valid g limit i p (launch g i p d n) := by
  have path : g.Route i (.copy d n :: ending g (i+n)) := ⟨ok,ending_ok ..⟩
  have suffix : Admits limit 0 (ending g (i+n)) := by simp [Admits,ending,no_matches]
  refine ⟨⟨path,admit_match.mpr ⟨hi,suffix⟩,by simp [Used,Entry.tokens,launch,Group.groups]⟩,
    launch_eq ..,?_⟩
  rw [launch_eq]
  exact state ready lo path

theorem joined (ready : Live g) (lo : p ≤ i) (hi : p ≤ limit)
    (ok : g.Allowed i (.copy d n)) (tail : Valid g limit (i+n) 0 x) :
    Valid g limit i p (join p d n x) := by
  have path : g.Route i (.copy d n :: x.tokens g) := ⟨ok,tail.path.1⟩
  have eq : (join p d n x).label = key p (.copy d n :: x.tokens g) := by
    rw [key_match tail.path.2.2]
    simp only [join,tail.exact]
  refine ⟨⟨path,admit_match.mpr ⟨hi,tail.path.2.1⟩,
    by simp [Used,Entry.tokens,join,Group.groups]⟩,eq,?_⟩
  rw [eq]
  exact state ready lo path

theorem atMatch_sound (ready : Live g) (lo : p ≤ i) (hi : p ≤ limit)
    (hist : History g limit (i+1) rows) (ok : g.Allowed i (.copy d n))
    (mem : x ∈ atMatch g rows i p d n) : Valid g limit i p x := by
  rcases List.mem_cons.mp mem with rfl | later
  · exact launch_valid ready lo hi ok
  obtain ⟨z,member,rfl⟩ := List.mem_map.mp later
  have ⟨pos,fit⟩ := ok.1.move
  exact joined ready lo hi ok ((hist (i+n) (Nat.add_le_add_left pos _) fit).sound _ member)

theorem atMatch_cover (ready : Live g) (lo : p ≤ i) (hist : History g limit (i+1) rows)
    (ok : g.Allowed i (.copy d n)) (le : d ≤ e)
    (path : Target g limit i p (.copy e n :: ts)) :
    ∃ x ∈ atMatch g rows i p d n, x.label.le (key p (.copy e n :: ts)) := by
  have tail : g.Route (i+n) ts := path.1.2
  by_cases existsCopy : Used 0 ts
  · have ⟨pos,fit⟩ := ok.1.move
    have good := hist (i+n) (Nat.add_le_add_left pos _) fit
    obtain ⟨z,present,cover⟩ := good.covers ts
      ⟨tail,(admit_match.mp path.2.1).2,existsCopy⟩
    have push := Label.push_monotone (good.sound _ present).state
      (state ready (Nat.zero_le _) tail) (active ready lo ok) cover
    rw [key_match existsCopy]
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z,present,rfl⟩),push.trans (nearer le _ _ _)⟩
  · refine ⟨_,List.mem_cons_self,?_⟩
    rw [launch_eq,no_copy tail existsCopy,ending,key_last,key_last]
    exact final_nearer le _ _ _

end RCompress.Zstd.BitPath
