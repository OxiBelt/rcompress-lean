import RCompress.Algorithms.AddressFold

namespace RCompress.Brotli.Resize
open LZ

variable {shared : Bool} {a : Window} {i : Nat}

theorem edge_live (ok : a.Valid shared) (lt : i < count a) :
    1008 ≤ edge a i ∧ edge a i ≤ a.size+1 := by
  have new := Nat.pow_le_pow_right (by decide : 0 < 2) (offered ok lt).1
  have old := Nat.pow_le_pow_right (by decide : 0 < 2) ok.1
  unfold edge Window.size
  omega

/-- Every distinguishing site can occur at a legal copy action
    given the stated initial history and one byte of shared prefix. -/
theorem witnessed (ok : a.Valid shared) (lt : i < count a) (ctx : ContextTables) :
    let ref : Reference := ⟨16,edge a i,2,0⟩
    let h : History := { bytes := Array.replicate (edge a i) 0 }
    let env : Environment := ⟨ctx,⟨#[5],[],none⟩,a.size,a.large⟩
    site h ref = (singleton a i).headD default ∧
    ∃ next, CopySpec env h ref next ∧ next.bytes.size ≤ h.bytes.size+2 := by
  dsimp only
  constructor
  · simp [site,singleton]
  · obtain ⟨low,high⟩ := edge_live ok lt
    have nz : edge a i ≠ 0 := by omega
    have access : edge a i ≤ min a.size (edge a i) + 1 := by omega
    have claim : ∃ y, copy ⟨ctx,⟨#[5],[],none⟩,a.size,a.large⟩
        { bytes := Array.replicate (edge a i) 0 } ⟨16,edge a i,2,0⟩ 2 = some y := by
      simp only [copy,History.available,Array.size_replicate,
        show (#[5] : Buffer).size = 1 by rfl,nz,access,↓reduceIte,Nat.le_refl]
      exact ⟨_,rfl⟩
    obtain ⟨_,next⟩ := claim
    exact ⟨_,copy_iff.mp next⟩

theorem largest :
    count ⟨24,false⟩ = 15 ∧ count ⟨23,false⟩ = 15 ∧
    count ⟨62,true⟩ = 53 ∧ count ⟨61,true⟩ = 53 := by decide +kernel

end RCompress.Brotli.Resize
