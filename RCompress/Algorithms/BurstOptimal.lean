import RCompress.Algorithms.BurstExit

namespace RCompress.Brotli.Encode.Optimal.Burst
open Cache

variable {m : Config} {p : Rates} {v : Live} {ss : List Item} {x : Column}
  {w : Nat} {later : Row} {ps : List Phrase} {score : Score} {i : Slot}

theorem candidate_ok (width : legal w)
    (valid : ∀ a ∈ ss, Feasible w (a.part v.base.last))
    (data : Minimal m p (bill (memo m p v.base)) ss x)
    (tail : Correct m p (endpoint v ss) ps later) (live : v.allowed.enabled i)
    (hit : score ∈ candidates (bill (memo m p v.base)) x later i) :
    (expand (memo m p v.base) i score).sound m p (view v.base i) (segment v.base.last ss ++ ps) := by
  obtain ⟨t,_,found⟩ := List.mem_filterMap.mp hit
  obtain ⟨plan,minimal,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨extra,fee,more⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨suffix,got,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  have route := data.sound minimal
  obtain ⟨sched,paid⟩ := toPackets width valid route fee
  obtain ⟨⟨t,after⟩,charged⟩ := (tail _ (exits route live)).sound _ got
  exact ⟨⟨t,sched.append after⟩,paid.append charged⟩

theorem candidate_low (width : legal w)
    (valid : ∀ a ∈ ss, Feasible w (a.part v.base.last))
    (data : Minimal m p (bill (memo m p v.base)) ss x)
    (tail : Correct m p (endpoint v ss) ps later) (live : v.allowed.enabled i)
    (other : Answer)
    (good : other.sound m p (view v.base i) (segment v.base.last ss ++ ps)) :
    ∃ score ∈ candidates (bill (memo m p v.base)) x later i, score.cost ≤ other.amount := by
  cases other with
  | mk n qs =>
    obtain ⟨⟨u,sched⟩,paid⟩ := good
    dsimp only at sched paid
    obtain ⟨a,b,z,rfl,head,rest⟩ := sched.split
    obtain ⟨h,k,rfl,base,more⟩ := paid.split
    obtain ⟨as,t,c,rentCost,path,toll,rfl,cheap⟩ := fromPackets width valid head base
    obtain ⟨y,best,le⟩ := data.cover path
    obtain ⟨out,done,low⟩ := (tail _ (exits path live)).cover ⟨k,b⟩ ⟨⟨_,rest⟩,more⟩
    have mem : t ∈ [Count.zero,.one,.two,.many] := by cases t <;> simp
    refine ⟨⟨y.amount+rentCost+out.amount,y.actions,out.packets⟩,
      List.mem_filterMap.mpr ⟨_,mem,?_⟩,?_⟩
    · simp [total,best,toll,done]
    · dsimp at low ⊢;omega

theorem correct (width : legal w)
    (valid : ∀ a ∈ ss, Feasible w (a.part v.base.last))
    (tail : Correct m p (endpoint v ss) ps later) :
    Correct m p v (segment v.base.last ss ++ ps) (transform m p v ss later) := by
  intro i live
  have data := optimal m p (bill (memo m p v.base)) ss
  simp only [get,transform,Array.getElem?_ofFn,i.isLt,↓reduceDIte,live,↓reduceIte,
    Option.join_some,applyTo]
  constructor
  · intro y got
    obtain ⟨score,yes,rfl⟩ := Option.map_eq_some_iff.mp got
    exact candidate_ok width valid data tail live (List.minOn?_mem yes)
  · intro y good
    obtain ⟨_,mem,le⟩ := candidate_low width valid data tail live y good
    have found := List.minOn?_eq_some_minOn (f := Score.cost) (List.ne_nil_of_mem mem)
    exact ⟨_,by rw [found];rfl,Nat.le_trans (List.apply_minOn_le_of_mem (f := Score.cost) mem) le⟩

end RCompress.Brotli.Encode.Optimal.Burst
