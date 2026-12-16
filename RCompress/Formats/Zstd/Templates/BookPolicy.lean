import RCompress.Formats.Zstd.Templates.ReuseFirst

namespace RCompress.Zstd.Templates
open Wire Huffman

def route (old : Option Book) (xs : Bytes) : Option Plan :=
  match previous old xs with
  | some a => some ⟨a,false⟩
  | none =>
    let a := Reduction.earliest xs
    if xs.all (fun x => decide (a.val ≤ x.toNat)) then some ⟨a,true⟩ else none

variable {old : Option Book} {p : Plan} {xs : Bytes}

theorem admitted (h : route old xs = some p) : p.valid old xs := by
  rw [route] at h
  split at h
  next a hit =>
    cases h
    have ok := reusable.mp hit
    exact ⟨ok.2,fun _ => ok.1⟩
  next =>
    dsimp only at h
    split at h
    next yes =>
      cases h
      obtain ⟨_,valid⟩ := (Reduction.accepts xs).mp yes
      exact ⟨(Reduction.below valid).2,by simp⟩
    next => contradiction

theorem missed (old : Option Book) (xs : Bytes) :
    route old xs = none ↔ ¬ ∃ p, Plan.valid p old xs := by
  constructor
  · rintro no ⟨p,valid⟩
    have yes := (Reduction.accepts xs).mpr ⟨_,valid.1⟩
    change xs.all (fun x => decide ((Reduction.earliest xs).val ≤ x.toNat)) = true at yes
    rw [route] at no
    cases hit : previous old xs <;> simp [yes,hit] at no
  · intro notValid
    cases e : route old xs with
    | none => rfl
    | some p => exact (notValid ⟨_,admitted e⟩).elim

theorem priorFirst (ok : p.valid old xs) (reuse : p.fresh = false) :
    route old xs = some p := by
  obtain ⟨a,f⟩ := p
  cases f
  · have hit : previous old xs = some a := reusable.mpr ⟨ok.2 rfl,ok.1⟩
    rw [route,hit]
  · contradiction

end RCompress.Zstd.Templates
