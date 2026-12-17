import RCompress.Formats.Brotli.Segmentation.ExactTraceSet

namespace RCompress.Brotli.Segment

def collision (d c : Nat) :=
  (List.range d).any fun i =>
    (List.range i).any fun j => digit d c i == digit d c j

theorem collision_iff {d c : Nat} : collision d c ↔
    ∃ i < d, ∃ j < i, digit d c i = digit d c j := by
  simp [collision,List.any_eq_true]

def turn (d n : Nat) := table d (List.replicate n (d-1))

def saturated (d n : Nat) :=
  (List.range (d^d)).filter fun c => collision d c || c == turn d n

def algebra (d : Nat) :=
  (List.range (d^d)).filter fun c =>
    collision d c || (List.range d).any (fun i => c == turn d i)

def observation (d n : Nat) := ((states d n).length,(catalogue d n).length)

/-- One period plus one repeated layer witnesses perpetual saturation.
    Check each member, including the identity carried by a full turn. -/
def verifies (d radius start : Nat) :=
  let g := graph d
  g.layer (start+d) == g.layer start &&
    g.through (start+d) == g.through radius &&
    catalogue d radius == algebra d &&
    (List.range d).all (fun i => states d (start+i) == saturated d i)

set_option maxRecDepth 4096 in
theorem fermentLayers :
    (List.range 10).map (observation 3) =
      [(1,1),(3,4),(7,11),(14,19),(18,23),(21,24),
       (22,24),(22,24),(22,24),(22,24)] ∧
    verifies 3 5 6 ∧ (algebra 3).length = 24 ∧
    (∀ i : Fin 3, (saturated 3 i.val).length = 22) := by
  decide +kernel

theorem fermentPeak :
    (catalogue 3 4).length = 23 ∧ (catalogue 3 5).length = 24 ∧
      (states 3 5).length = 21 ∧ (states 3 6).length = 22 := by decide +kernel

end RCompress.Brotli.Segment
