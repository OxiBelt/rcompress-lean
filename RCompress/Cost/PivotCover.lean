import RCompress.Pipeline.Waves

namespace RCompress.Pivot

/-- Query positions form [lo,stop). A free base at zero is available.
    A paid anchor can reach b indices back or f forward. -/
structure Grid where
  lo : Nat
  stop : Nat
  b : Nat
  f : Nat
  deriving Inhabited, Repr

namespace Grid

def start (g : Grid) := max g.lo (g.f+1)
def width (g : Grid) := g.b+1+g.f
def count (g : Grid) := LZ.rounds g.width (g.stop-g.start)
def point (g : Grid) (i : Nat) := min (g.start+g.width*i+g.b) (g.stop-1)
def anchors (g : Grid) := (List.range g.count).map g.point
def slot (g : Grid) (q : Nat) := (q-g.start)/g.width
def pivot (g : Grid) (q : Nat) := if q ≤ g.f then 0 else g.point (g.slot q)
def near (g : Grid) (q a : Nat) := a ≤ q+g.b ∧ q ≤ a+g.f
def Covers (g : Grid) (xs : List Nat) :=
  ∀ q, g.lo ≤ q → q < g.stop → ∃ a ∈ 0::xs, g.near q a

variable {g : Grid} {q i : Nat}

theorem pos (g : Grid) : 0 < g.width := by unfold width;omega

theorem cheap (g : Grid) : g.anchors.length = g.count := by simp [anchors]

theorem minimum {xs : List Nat} (valid : g.Covers xs) : g.count ≤ xs.length := by
  let spaces := xs.flatMap (fun a => List.range' (a-g.b) g.width)
  have sub : List.range' g.start (g.stop-g.start) ⊆ spaces := by
    intro t h
    obtain ⟨lo,hi⟩ := List.mem_range'_1.mp h
    unfold start at lo hi
    obtain ⟨a,mem,nearby⟩ := valid t (by omega) (by omega)
    rw [List.mem_cons] at mem
    unfold near at nearby
    exact List.mem_flatMap.mpr ⟨a,mem.resolve_left (by omega),
      List.mem_range'_1.mpr (by unfold width;omega)⟩
  have cap := (List.nodup_range' 1).length_le_of_subset sub
  simp only [spaces,List.length_range',List.length_flatMap,List.map_const',List.sum_replicate_nat] at cap
  exact (LZ.rounds_le g.pos).mpr cap

theorem index (s : g.start ≤ q) (t : q < g.stop) : g.slot q < g.count := by
  have bound : g.stop-g.start ≤ g.count*g.width := LZ.capacity g.pos (g.stop-g.start)
  exact (Nat.div_lt_iff_lt_mul g.pos).mpr (by omega)

theorem placed (within : i < g.count) : g.lo ≤ g.point i ∧ g.point i < g.stop := by
  have room : i*g.width < g.stop-g.start :=
    Nat.lt_of_not_ge fun h => Nat.not_le_of_gt within ((LZ.rounds_le g.pos).mpr h)
  unfold point
  unfold start at *
  omega

theorem found (lo : g.lo ≤ q) (hi : q < g.stop) :
    g.pivot q ∈ 0::g.anchors ∧ g.near q (g.pivot q) := by
  rw [pivot]
  split
  next small => exact ⟨List.mem_cons_self,by unfold near;omega⟩
  next large =>
    have s : g.start ≤ q := by unfold start;omega
    have e : (q-g.start)%g.width+g.width*(g.slot q) = q-g.start := Nat.mod_add_div ..
    have m : (q-g.start)%g.width < g.b+1+g.f := Nat.mod_lt _ g.pos
    exact ⟨List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨_,List.mem_range.mpr (index s hi),rfl⟩),by unfold near point;omega⟩

theorem optimal (g : Grid) : g.Covers g.anchors ∧ ∀ xs, g.Covers xs → g.anchors.length ≤ xs.length :=
  ⟨fun _ lo hi => ⟨_,found lo hi⟩,fun _ ok => (cheap g).symm ▸ minimum ok⟩

end Grid
end RCompress.Pivot
