import RCompress.Algorithms.Waves.ChainOrder
import RCompress.Algorithms.Waves.ScheduleTable
import RCompress.Algorithms.Waves.WaveProfiles

namespace RCompress.LZ.Wave.Shortcut

def skip (cap i : Nat) : Token → Nat
  | .copy d _ => periods cap d i
  | .lit _ => 0

theorem raises {a b : Nat} (le : a ≤ b) (i : Nat) (t : Token) :
    skip a i t ≤ skip b i t := by
  cases t with
  | lit => exact Nat.le_refl _
  | copy d n =>
    have h := Nat.div_le_div_right (c := d) le
    rw [skip,skip,periods,periods]
    exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left ..) (Nat.sub_le_sub_right h _),
      Nat.min_le_right ..⟩

theorem continuous {d i cap : Nat} (live : periods cap d i ≠ 0) :
    d ≤ i ∧ periods cap d i ≤ periods cap d (i-d)+1 := by
  have pos : 0 < d := by
    by_cases zero : d = 0
    · simp [periods,zero] at live
    · omega
  have le : d ≤ i := by
    by_cases low : i < d
    · simp [periods,Nat.div_eq_of_lt low] at live
    · omega
  refine ⟨le,?_⟩
  have eq := Nat.div_eq_sub_div pos le
  unfold periods
  rw [eq]
  generalize cap/d = y, (i-d)/d = x
  omega

theorem cell {j : Nat} {ts : List Token} (pos : 0 < j) (le : j ≤ (Wave.program ts).length) :
    ∃ a t b i, ts = a ++ t::b ∧ j = (Wave.program a).length+i+1 ∧ i < t.size := by
  induction ts generalizing j with
  | nil => change j ≤ 0 at le;omega
  | cons t ts ih =>
    change j ≤ (Wave.spell t ++ Wave.program ts).length at le
    rw [List.length_append,spell_size] at le
    by_cases first : j ≤ t.size
    · exact ⟨[],t,ts,j-1,rfl,by change j = 0+_+1;omega,by omega⟩
    · obtain ⟨a,x,b,i,eq,num,fit⟩ := ih (j := j-t.size) (by omega) (by omega)
      refine ⟨t::a,x,b,i,by rw [eq];rfl,?_,fit⟩
      rw [Wave.program,List.flatMap_cons,List.length_append,spell_size,← Wave.program]
      omega

theorem placed (cap : Nat) (a b : List Token) (t : Token) {i : Nat} (ok : i < t.size) :
    let j := (Wave.program a).length+i+1
    parent (program cap (a++t::b)) j =
      ancestor (Wave.program (a++t::b)) (skip cap i t + 1) j := by
  dsimp only
  have eq := length cap a
  cases t with
  | lit x =>
    have zero : i = 0 := by change i < 1 at ok;omega
    subst i
    change parent _ _ = parent (Wave.program (a++Token.lit x::b)) ((Wave.program a).length+0+1)
    have read (p q : List Op) : parent (p++([.byte x]++q)) (p.length+1) = 0 := by
      rw [parent,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self];rfl
    simp only [Wave.program,program,List.flatMap_append,List.flatMap_cons,spell,Wave.spell] at *
    rw [read,← eq,read]
  | copy d n =>
    change i < n at ok
    have h : periods cap d i*d ≤ i :=
      Nat.le_trans (Nat.mul_le_mul_right d (Nat.min_le_right ..)) (Nat.div_mul_le_self ..)
    simp only [Wave.program,program,List.flatMap_append,List.flatMap_cons,spell,Wave.spell,skip] at *
    rw [chain _ _ _ ok h,parent,List.getElem?_append_right (by omega),eq,
      Nat.add_sub_cancel_left,List.getElem?_append_left (by rw [copySize];exact ok),copy,
      List.getElem?_map,List.getElem?_range ok]
    rfl

end RCompress.LZ.Wave.Shortcut

namespace RCompress.LZ.Wave.Shortcut

theorem order (cap : Nat) (ts : List Token) : Chain.Ordered (Wave.program ts) (program cap ts) := by
  refine ⟨shortens ..,?_⟩
  intro j le
  by_cases start : j = 0
  · subst j;exact Chain.reflexive _ 0
  obtain ⟨a,t,b,i,rfl,rfl,ok⟩ := cell (by omega : 0 < j) le
  rw [placed cap a b t ok]
  by_cases direct : skip cap i t = 0
  · rw [direct]
    have next := Nat.le_trans (parent_le (Wave.program (a++t::b)) _) le
    obtain ⟨k,_,eq⟩ := (shortens cap (a++t::b)).parent _ next
    exact ⟨k,eq⟩
  · cases t with
    | lit => exact (direct rfl).elim
    | copy d n =>
      have ⟨low,high⟩ := continuous (d := d) (i := i) direct
      change i < n at ok
      have point : parent (Wave.program (a++Token.copy d n::b)) ((Wave.program a).length+i+1) =
          (Wave.program a).length+(i-d)+1 := by
        simp only [Wave.program,List.flatMap_append,List.flatMap_cons,Wave.spell]
        rw [jump d _ _ ok];omega
      rw [point,placed cap a b _ (i := i-d) (by change i-d < n;omega),← point]
      let xs := Wave.program (a++Token.copy d n::b)
      let x := (Wave.program a).length+i+1
      have eq : ancestor xs (periods cap d (i-d)+1) (parent xs x) =
          ancestor xs (1+(periods cap d (i-d)+1)) x := (Wave.add xs 1 (periods cap d (i-d)+1) x).symm
      rw [skip,skip,eq]
      exact Chain.farther _ (by omega) _

theorem ahead {x y : Nat} (le : x ≤ y) (ts : List Token) :
    Chain.Ahead (Wave.program ts) (program x ts) (program y ts) := by
  intro j fit
  by_cases empty : j = 0
  · subst j;exact Chain.reflexive _ 0
  obtain ⟨a,t,b,i,rfl,rfl,inside⟩ := cell (by omega : 0 < j) fit
  rw [placed y a b t inside,placed x a b t inside]
  exact Chain.farther _ (Nat.succ_le_succ (raises le _ _)) _

end RCompress.LZ.Wave.Shortcut

namespace RCompress.LZ.Wave.Shortcut

variable {ts : List Token} {tasks : List Task} {menu : List Mode} {f : Fee}
    {a b : Nat}

theorem monotone (le : a ≤ b) (ok : Schedule menu (program a ts) tasks) :
    Schedule menu (program b ts) tasks :=
  Chain.keeps (order a ts) (ahead le ts) (length b ts) ok

theorem useful (le : a ≤ b) {x : DP.Path} (hit : DP.solve menu f (program a ts) = some x) :
    ∃ y, DP.solve menu f (program b ts) = some y ∧ y.cost ≤ x.cost := by
  obtain ⟨best,eq⟩ := DP.solved hit
  rw [eq]
  exact (DP.optimal ..).covers _ (by rw [List.take_length];exact monotone le best.1)

theorem covers (le : a ≤ b) {α : Type} (g : Metric α) {x : Label α}
    (mem : x ∈ g.solve menu (program a ts)) :
    ∃ y ∈ g.solve menu (program b ts), g.le y.price x.price := by
  obtain ⟨live,eq⟩ := g.valid mem
  rw [eq]
  exact g.covers (monotone le live)

end RCompress.LZ.Wave.Shortcut
