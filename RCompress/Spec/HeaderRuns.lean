import RCompress.Formats.Deflate.HeaderEncode

/-! Retain the run commands and their numeric prices. A zero price
    disables a symbol. Code bits enter only at the format boundary. -/
namespace RCompress.Deflate.Describe
open RCompress.Deflate.Dynamic Wire PrefixCode

abbrev Prices := Nat → Nat

def charge (p : Prices) (r : Run) := p r.symbol + countBits r.symbol

def cost (p : Prices) (rs : List Run) := (rs.map (charge p)).sum

def render (a : Alphabet) (rs : List Run) := rs.flatMap (Run.bits · a)

def Allowed (p : Prices) (prev : Option Nat) (r : Run) :=
  0 < p r.symbol ∧ r.enabled prev ∧ r.extra < 2^countBits r.symbol

inductive Plan (p : Prices) : Option Nat → List Nat → List Run → Prop where
  | empty (prev) : Plan p prev [] []
  | step {prev r xs rs} : Allowed p prev r →
    Plan p (some (r.value prev)) xs rs →
    Plan p prev (List.replicate r.count (r.value prev) ++ xs) (r :: rs)

def Agrees (p : Prices) (a : Alphabet) :=
  ∀ s, (0 < p s ↔ a.active s) ∧ (a.active s → (a.word s).length = p s)

def prices (m : Metadata) : Prices := width (scatter m.fields)

theorem correspond (m : Metadata) : Agrees (prices m) m.alphabet :=
  fun _ => ⟨Iff.rfl,fun _ => book_size ..⟩

variable {p : Prices} {a : Alphabet} {prev : Option Nat} {xs ys : List Nat} {rs ss : List Run}
  {bits : Bits} {r : Run}

theorem allowed (ok : Agrees p a) : Allowed p prev r ↔ r.Valid a prev := by
  rw [Allowed,Run.Valid,(ok _).1]

@[simp] theorem cost_cons (p : Prices) (r : Run) (rs : List Run) :
    cost p (r::rs) = charge p r + cost p rs := rfl

@[simp] theorem cost_append (p : Prices) (rs ss : List Run) :
    cost p (rs++ss) = cost p rs + cost p ss := by simp [cost]

theorem Plan.encode (plan : Plan p prev xs rs) (ok : Agrees p a) :
    Widths a prev xs (render a rs) ∧ (render a rs).length = cost p rs := by
  induction plan with
  | empty => exact ⟨.done _,rfl⟩
  | @step prev r xs rs legal _ ih =>
    have valid := (allowed ok).mp legal
    rw [show render a (r::rs) = r.bits a ++ render a rs by rfl]
    refine ⟨.step (Run.spec valid) ih.1,?_⟩
    rw [List.length_append,ih.2,cost_cons,Run.bits,List.length_append,
      (ok _).2 valid.1,low_length,charge]

theorem decode (ok : Agrees p a) (wire : Widths a prev xs bits) :
    ∃ rs, Plan p prev xs rs ∧ bits = render a rs := by
  induction wire with
  | done => exact ⟨[],.empty _,rfl⟩
  | step cmd _ ih =>
    obtain ⟨r,valid,rfl,rfl,rfl⟩ := cmd.fields
    obtain ⟨rs,tail,rfl⟩ := ih
    exact ⟨_,.step ((allowed ok).mpr valid) tail,rfl⟩

theorem Plan.length (h : Plan p prev xs rs) : rs.length ≤ xs.length := by
  induction h with
  | empty => simp
  | @step prev r xs rs _ _ ih =>
    rw [List.length_append,List.length_replicate,List.length_cons]
    have := r.positive
    omega

theorem Plan.nil (ok : Plan p prev [] rs) : rs = [] := by
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ok.length)

theorem Plan.start {w : Nat} (ok : Plan p prev (w::xs) rs) :
    ∃ r tail more, rs = r::more ∧ Allowed p prev r ∧ r.value prev = w ∧
      xs = List.replicate (r.count-1) w ++ tail ∧ Plan p (some w) tail more := by
  generalize eq : w :: xs = all at ok
  cases ok with
  | empty => contradiction
  | @step _ r tail more legal follow =>
    rw [show r.count = r.count-1+1 by have := r.positive;omega,List.replicate_succ,
      List.cons_append] at eq
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    exact ⟨r,tail,more,rfl,legal,rfl,rfl,follow⟩

end RCompress.Deflate.Describe
