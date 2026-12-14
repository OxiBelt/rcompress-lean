import RCompress.Formats.Brotli.WindowAddress
import RCompress.Formats.Brotli.Instruction

namespace RCompress.Brotli.Resize

def resize (e : Environment) (w : Nat) := { e with window := w }

def site (h : History) (v : Reference) : Site := ⟨h.bytes.size,v.distance⟩

variable {e : Environment} {w k : Nat} {h next : History} {v : Reference}

theorem copy_eq (matchAt :
    min e.window (need (site h v)) = min w (need (site h v))) (credit : Nat) :
    copy (resize e w) h v credit = copy e h v credit := by
  simp only [site,need] at matchAt
  by_cases within : v.distance ≤ h.available e.window
  · have other : v.distance ≤ h.available w := by unfold History.available at *; omega
    have pre := Nat.le_trans within (Nat.le_add_right _ e.sources.lz.size)
    have after := Nat.le_trans other (Nat.le_add_right _ e.sources.lz.size)
    simp [copy,resize,within,other,pre,after]
  · have eq : h.available w = h.available e.window := by unfold History.available at *; omega
    simp [copy,resize,eq]

theorem copy_spec (matchAt :
    min e.window (need (site h v)) = min w (need (site h v))) :
    CopySpec (resize e w) h v next ↔ CopySpec e h v next := by
  have le : next.bytes.size ≤ h.bytes.size+next.bytes.size := by omega
  have proof := congrArg (fun got => got = some next) (copy_eq matchAt next.bytes.size)
  exact iff_of_eq (by simpa only [copy_iff,le,and_true] using proof)

def sites (h : History) (op : Instruction) :=
  match op.reference with
  | none => []
  | some ref => [site (h.put op.literals) ref]

def charge (position : Nat) (op : Instruction) : Nat :=
  match op.reference with
  | none => 0
  | some ref => min (position+op.literals.length) ref.distance

variable {op : Instruction}

theorem account (h : History) (op : Instruction) :
    bound (sites h op) = charge h.bytes.size op := by
  cases eq : op.reference <;> simp [sites,charge,eq,bound,site,need,History.put]

theorem applies (matchAt : min e.window (charge h.bytes.size op) =
    min w (charge h.bytes.size op)) :
    Applies (resize e w) h op next ↔ Applies e h op next := by
  cases eq : op.reference with
  | none => simp [Applies,eq]
  | some v =>
    rw [← account,sites,eq,bound,bound,Nat.max_zero] at matchAt
    simp only [Applies,eq,copy_spec matchAt]

theorem same_instruction (matchAt : min e.window (charge h.bytes.size op) =
    min w (charge h.bytes.size op)) :
    issue (resize e w) h k op = issue e h k op := by
  cases eq : op.reference with
  | none => simp [issue,eq]
  | some v =>
    rw [← account,sites,eq,bound,bound,Nat.max_zero] at matchAt
    simp only [issue,eq,copy_eq matchAt]

end RCompress.Brotli.Resize
