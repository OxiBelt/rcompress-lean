import RCompress.Algorithms.SuffixTable

/-! Assign each admissible copy length only to the nearest supplied
    distance that can encode it. Increasing match records represent
    disjoint intervals of lengths. -/
namespace RCompress.LZ

namespace Span

def trim (floor : Nat) : List Span → List Span
  | [] => []
  | s::ss =>
    if floor < s.hi then ⟨s.distance,floor+1,s.hi⟩ :: trim s.hi ss
    else trim floor ss

def sorted (ss : List Span) := ss.Pairwise fun a b => a.distance < b.distance

variable {ss : List Span} {floor n top : Nat} {s : Span}

theorem trim_sound (low : ∀ t ∈ ss, t.lo ≤ floor+1)
    (mem : s ∈ trim floor ss) : floor < s.lo ∧ s.lo ≤ s.hi ∧
    ∃ v ∈ ss, v.distance = s.distance ∧ v.lo ≤ s.lo ∧ v.hi = s.hi := by
  induction ss generalizing floor with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp low
    rw [trim] at mem
    split at mem
    next more =>
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨Nat.lt_succ_self _,more,x,List.mem_cons_self,rfl,head,rfl⟩
      · have limit : ∀ v ∈ xs, v.lo ≤ x.hi+1 := by
          intro v h;have := tail v h;omega
        obtain ⟨lt,le,v,inList,data⟩ := ih limit later
        exact ⟨by omega,le,v,List.mem_cons_of_mem _ inList,data⟩
    next =>
      obtain ⟨lt,le,v,inList,data⟩ := ih tail mem
      exact ⟨lt,le,v,List.mem_cons_of_mem _ inList,data⟩

theorem trim_cover (order : sorted ss) (mem : s ∈ ss) (gt : floor < n) (hi : n ≤ s.hi) :
    ∃ r ∈ trim floor ss, r.distance ≤ s.distance ∧ r.lo ≤ n ∧ n ≤ r.hi := by
  induction ss generalizing floor with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp order
    rw [trim]
    split
    next more =>
      by_cases covers : n ≤ x.hi
      · have near : x.distance ≤ s.distance := by
          rcases List.mem_cons.mp mem with rfl | h
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (first s h)
        exact ⟨_,List.mem_cons_self,near,gt,covers⟩
      · have later := (List.mem_cons.mp mem).resolve_left (by intro e;subst x;omega)
        obtain ⟨r,h,ok⟩ := ih tail later (Nat.lt_of_not_ge covers)
        exact ⟨r,List.mem_cons_of_mem _ h,ok⟩
    next =>
      exact ih tail ((List.mem_cons.mp mem).resolve_left (by intro e;subst x;omega)) gt

theorem trim_bound (cap : ∀ v ∈ ss, v.hi ≤ top) (floor : Nat) :
    ((trim floor ss).flatMap Span.tokens).length ≤ top-floor := by
  induction ss generalizing floor with
  | nil => simp [trim]
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp cap
    rw [trim]
    split
    next gain =>
      rw [List.flatMap_cons,List.length_append,tokens,List.length_map,List.length_range']
      have := ih tail x.hi
      dsimp only
      omega
    next => exact ih tail _

end Span

namespace Graph

variable {g : Graph} {i : Nat} {js : List Nat}

theorem increasing (order : js.Pairwise (· > ·)) :
    Span.sorted (js.filterMap (g.test i)) := by
  induction js with
  | nil => simp [Span.sorted]
  | cons j js ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    rw [List.filterMap_cons]
    cases eq : g.test i j with
    | none => exact ih rest
    | some s =>
      obtain ⟨lt,dist,_⟩ := tested eq
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih rest⟩
      intro t mem
      obtain ⟨k,inside,hit⟩ := List.mem_filterMap.mp mem
      have := (tested hit).2.1
      have := first k inside
      omega

theorem bounds {s : Span} (mem : s ∈ g.candidates i) :
    s.lo = minimum g.limits ∧ s.lo ≤ s.hi ∧ s.hi ≤ cap g.limits g.input i := by
  obtain ⟨_,_,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨_,_,lo,le,hi,_⟩ := tested hit
  exact ⟨lo,le,hi⟩

def thin (g : Graph) (i : Nat) := Span.trim (minimum g.limits-1) (g.candidates i)

theorem thin_bound (g : Graph) (i : Nat) :
    ((g.thin i).flatMap Span.tokens).length ≤
      cap g.limits g.input i - (minimum g.limits-1) :=
  Span.trim_bound (fun _ mem => (bounds mem).2.2) _

theorem thin_valid {s : Span} (mem : s ∈ g.thin i) {n : Nat} (lo : s.lo ≤ n) (hi : n ≤ s.hi) :
    g.Allowed i (.copy s.distance n) := by
  have legal : ∀ t ∈ g.candidates i, t.lo ≤ (minimum g.limits-1)+1 := by
    intro v h
    rw [(bounds h).1]
    omega
  obtain ⟨_,_,v,head,eq,l,h⟩ := Span.trim_sound legal mem
  exact span_iff.mp ⟨v,head,eq,Nat.le_trans l lo,h.symm ▸ hi⟩

theorem thin_cover (order : g.Ordered) {n d : Nat} (h : g.Allowed i (.copy d n)) :
    ∃ r ∈ g.thin i, r.distance ≤ d ∧ r.lo ≤ n ∧ n ≤ r.hi := by
  have sorted : Span.sorted (g.candidates i) := increasing (order i).take
  obtain ⟨s,mem,rfl,lo,hi⟩ := span_iff.mpr h
  have := (bounds mem).1
  have positive : 0 < minimum g.limits := Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..)
  exact Span.trim_cover sorted mem (by omega) hi

end Graph
end RCompress.LZ
