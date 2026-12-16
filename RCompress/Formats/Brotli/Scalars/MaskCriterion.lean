import RCompress.Formats.Brotli.Scalars.ResidueFamily

namespace RCompress.Brotli.Scalars

namespace Mask

def select (m d : Nat) : Mask :=
  if Allowed m d then
    if m = 1 then any
    else if m = 128 then low7 ⟨d%128,Nat.mod_lt _ (by decide)⟩
    else if m = 2048 then low11 ⟨d%2048,Nat.mod_lt _ (by decide)⟩
    else only ⟨d%65536,Nat.mod_lt _ (by decide)⟩
  else reject

theorem selected {m d : Nat} (ok : Supported m) (lo : d < m) (p : Parameter) :
    (select m d).Allows p ↔ displacement p%m = d := by
  rw [parameter ok lo,select]
  by_cases active : Allowed m d
  · rw [ite_eq_left active,and_iff_right active]
    simp [Supported] at ok
    rcases ok with rfl|rfl|rfl|rfl|rfl <;>
      simp [Allows,key,step,stride] <;> omega
  · rw [ite_eq_right active]
    simp [active,bottom]

theorem nested {a b : Mask} (liveA : a ≠ reject) (liveB : b ≠ reject)
    (narrow : a.step ≤ b.step) : a.step ∣ b.step := by
  have x := (live liveA).2
  have y := (live liveB).2
  generalize a.step = m at *
  generalize b.step = n at *
  simp [Supported] at x y
  rcases x with rfl|rfl|rfl|rfl|rfl <;> rcases y with rfl|rfl|rfl|rfl|rfl <;>
    first | decide | omega

theorem test {a b : Mask} {p : Parameter} (narrow : a.step ≤ b.step)
    (ok : b.Allows p) : a.Allows p ↔ a.Allows b.first := by
  by_cases no : a = reject
  · subst a;simp [bottom]
  have d := nested no ok.1 narrow
  have eq : p.val%a.step = b.first.val%a.step := by
    rw [← Nat.mod_mod_of_dvd p.val d,ok.2];rfl
  rw [Allows,Allows,eq]

end Mask

end RCompress.Brotli.Scalars
