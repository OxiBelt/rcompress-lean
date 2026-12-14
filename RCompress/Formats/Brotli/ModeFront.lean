import RCompress.Formats.Brotli.ModeCover

namespace RCompress.Brotli.Bridge.Menu
open Wire Resize

def best (p : Image) (target : Bool) :=
  let z := key p
  let xs := candidates p target
  xs.filter fun w => xs.all fun u =>
    decide ((objective z u).NoWorse (objective z w) → objective z u = objective z w)

def Feasible (p : Image) (target : Bool) (c : Cost) :=
  ∃ w, p.Allows target w ∧ cost p w = c

variable {p : Image} {target shared : Bool} {w : Window}
  {t : ContextTables} {d : Sources} {file : Bytes} {k : Nat}

theorem two (p : Image) (target : Bool) : (best p target).length ≤ 2 := by
  refine Nat.le_trans (List.length_filter_le ..) ?_
  unfold candidates
  dsimp only
  refine Nat.le_trans (List.length_filter_le ..) ?_
  split <;> simp

theorem membership :
    w ∈ best p target ↔ w ∈ candidates p target ∧
      ∀ u ∈ candidates p target, (cost p u).NoWorse (cost p w) → cost p u = cost p w := by
  rw [best,List.mem_filter]
  apply and_congr_right
  intro win
  rw [List.all_eq_true]
  apply forall_congr'
  intro u
  apply forall_congr'
  intro hit
  rw [decide_eq_true_eq,objective_eq (mem_candidates.mp hit).2.1,
    objective_eq (mem_candidates.mp win).2.1]

theorem efficient (ok : p.Valid t d shared k file) (c : Cost) :
    c ∈ (best p target).map (cost p) ↔ Cost.Efficient (Feasible p target) c := by
  constructor
  · intro mem
    obtain ⟨w,hit,rfl⟩ := List.mem_map.mp mem
    obtain ⟨yes,top⟩ := membership.mp hit
    refine ⟨⟨_,(mem_candidates.mp yes).2.1,rfl⟩,?_⟩
    rintro _ ⟨v,legal,rfl⟩ cheap
    obtain ⟨b,seed,small⟩ := coverage ok legal
    have eq := top _ seed (small.trans cheap)
    rw [eq] at small
    exact cheap.antisymm small
  · rintro ⟨⟨v,legal,rfl⟩,top⟩
    obtain ⟨w,seed,low⟩ := coverage ok legal
    have eq := top _ ⟨_,(mem_candidates.mp seed).2.1,rfl⟩ low
    refine List.mem_map.mpr ⟨w,membership.mpr ⟨seed,?_⟩,eq⟩
    intro u hit
    rw [eq]
    exact top _ ⟨_,(mem_candidates.mp hit).2.1,rfl⟩

theorem usable (yes : parse t d shared k file = some p) (hit : w ∈ best p target) :
    convert t d shared target k w file = some (serialize w p.rows) ∧
      decode t d target k (serialize w p.rows) = some p.history.bytes.toList := by
  have ok := parse_sound yes
  have allow := (mem_candidates.mp (membership.mp hit).1).2.1
  exact ⟨convert_iff.mpr ⟨_,ok,allow,rfl⟩,(ok.move allow).decoded⟩

/-- Choosing the smallest admissible declaration costs at most a
    single extra byte, independently of the number of meta-blocks. -/
theorem regret (ok : p.Valid t d shared k file) (legal : p.Allows target w) :
    (serialize (first p) p.rows).length ≤ (serialize w p.rows).length + 1 := by
  obtain ⟨head,low⟩ := first_valid ok legal
  cases mode : w.large with
  | true =>
    have maxWidth : (first p).wire.length ≤ w.wire.length := by
      rw [large_width mode,width]
      repeat' first | omega | split
    have result := (no_more ok head legal low maxWidth).1
    unfold cost at result
    dsimp only at result;omega
  | false =>
    have cap : w.bits ≤ 24 := by simpa [Window.Valid,mode] using legal.1.2
    have flag : (first p).large = false := by
      simp [first,show ¬24 < level p by omega]
    have short := ordinary_width head.1 flag
    have long := ordinary_width legal.1 mode
    rw [← exact_quote,← exact_quote,quoteBytes,quoteBytes,flag,mode]
    unfold PhaseMap.octets;omega

def tiny : Image := ⟨⟨10,true⟩,[Spectrum.ending],{},0⟩

theorem tight (t : ContextTables) (d : Sources) :
    parse t d true 0 (serialize ⟨10,true⟩ [Spectrum.ending]) = some tiny ∧
    best tiny true = [⟨10,false⟩,⟨16,false⟩] ∧
    (best tiny true).map (objective (key tiny)) = [⟨16,0,1008⟩,⟨8,0,65520⟩] := by
  refine ⟨parse_complete ⟨by simp [tiny,Window.Valid],Nat.le_refl _,[],
    .last (.part stop_ok .empty),rfl,rfl⟩,?_⟩
  decide +kernel

end RCompress.Brotli.Bridge.Menu
