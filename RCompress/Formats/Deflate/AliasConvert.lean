import RCompress.Cost.AliasPlanCost

namespace RCompress.Deflate.Variant.Repair
open Wire LZ

/-- A syntax-only transducer. The byte suffix is separate and unchanged. -/
def convert (rule : Dynamic.Rule) (k : Nat) (xs : Bytes) : Option (Bytes × Bytes) := do
  let (rs,tail) ← collect rule k xs
  return (lower rs,tail)

variable {rule : Dynamic.Rule} {w k : Nat} {h xs out tail : Bytes}

theorem converted (hit : receive rule w h k xs = some (out,tail)) :
    ∃ rs, collect rule k xs = some (rs,tail) ∧
      convert rule k xs = some (lower rs,tail) ∧
      readStream rule w h k (lower rs++tail) = some (out,tail) ∧
      ∀ ps, From rs ps → (lower rs).length ≤ (write ps).length := by
  obtain ⟨size,_,⟨rs,wire,expansion⟩,rfl⟩ := file_iff.mp hit
  have seen := (collect_iff (tail := tail)).mpr ⟨Nat.le_trans expansion.progress size,_,wire,rfl⟩
  exact ⟨_,seen,by simp [convert,seen],
    stream_iff.mpr ⟨size,_,correct wire expansion,rfl⟩,fun _ => minimum⟩

/-- The validated version also checks match availability and credit. -/
def verify (rule : Dynamic.Rule) (w : Nat) (h : Bytes) (k : Nat) (xs : Bytes) := do
  let (rs,tail) ← collect rule k xs
  let p := Fused.policy w
  let (out,_) ← (feed p (start p h k) (atoms rs)).toOption
  return (lower rs,out,tail)

theorem erased (rule : Dynamic.Rule) (w : Nat) (h : Bytes) (k : Nat) (xs : Bytes) :
    (verify rule w h k xs).map Prod.snd = receive rule w h k xs := by
  rw [verify,receive]
  cases collect rule k xs with
  | none => rfl
  | some data =>
    obtain ⟨rs,r⟩ := data
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases (feed (Fused.policy w) (start (Fused.policy w) h k) (atoms rs)).toOption <;> rfl

theorem valid {raw : Bytes} (hit : verify rule w h k xs = some (raw,out,tail)) :
    receive rule w h k xs = some (out,tail) ∧
    readStream rule w h k (raw++tail) = some (out,tail) := by
  have left := erased rule w h k xs
  rw [hit] at left
  have got : receive rule w h k xs = some (out,tail) := left.symm
  obtain ⟨rs,seen,_,replay,_⟩ := converted got
  rw [verify,seen] at hit
  simp only [Option.bind_eq_bind,Option.bind_some] at hit
  obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp hit
  cases eq
  exact ⟨got,replay⟩

end RCompress.Deflate.Variant.Repair
