import RCompress.Formats.Zstd.Joint.FeasibleMaximum

namespace RCompress.Zstd.Joined.Stored.Compact.Context.Sweep

def matchesFor (i : Nat) (l : Peak) (cs : List Peak) :=
  cs.filter (fun c => decide (0 < c.pos ∧ l.pos+3*c.pos ≤ i))

def charged (i : Nat) (cs : List Peak) (l : Peak) :=
  (peak (matchesFor i l cs)).map (fun c => Peak.mk l.pos (l.value+c.value))

def limits (i : Nat) (t : Table) := t.ls.filterMap (charged i t.cs)

def Compatible (credit : Int) (l p : Peak) := p.pos < l.pos → l.value+p.value ≤ credit

def Safe (credit : Int) (ls ps : List Peak) :=
  ∀ l ∈ ls, ∀ p ∈ ps, Compatible credit l p

variable {credit : Int} {t : Table} {i : Nat}

theorem visible {l p c : Peak} {cs : List Peak} :
    c ∈ matchesFor i l cs ∧ p.pos < l.pos ↔ c ∈ cs ∧ Active i l.pos c.pos p.pos := by
  simp only [matchesFor,List.mem_filter,decide_eq_true_eq,Active]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2,h.1.2.2⟩,
    fun h => ⟨⟨h.1,h.2.1,h.2.2.2⟩,h.2.2.1⟩⟩

theorem enough : Safe credit (limits i t) t.ps ↔ Checks i t credit := by
  constructor
  · intro valid l hl c hc p hp ok
    have ⟨hit,low⟩ := visible.mpr ⟨hc,ok⟩
    have best := highest (matchesFor i l t.cs)
    cases eq : peak (matchesFor i l t.cs) with
    | none =>
      rw [eq,Best] at best
      rw [best] at hit
      contradiction
    | some z =>
      rw [eq,Best] at best
      have kept : Peak.mk l.pos (l.value+z.value) ∈ limits i t :=
        List.mem_filterMap.mpr ⟨l,hl,by rw [charged,eq];rfl⟩
      have high := best.2 _ hit
      have sum := valid _ kept p hp low
      change l.value+z.value+p.value ≤ credit at sum
      unfold Margin;omega
  · intro valid a kept p hp small
    obtain ⟨l,hl,eq⟩ := List.mem_filterMap.mp kept
    obtain ⟨c,chosen,rfl⟩ := Option.map_eq_some_iff.mp eq
    have best := highest (matchesFor i l t.cs)
    rw [chosen,Best] at best
    have ⟨hc,live⟩ := visible.mp ⟨best.1,small⟩
    exact valid l hl c hc p hp live

theorem fewer (i : Nat) (t : Table) : (limits i t).length ≤ t.ls.length :=
  List.length_filterMap_le ..

end RCompress.Zstd.Joined.Stored.Compact.Context.Sweep
