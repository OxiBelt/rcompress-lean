import RCompress.Formats.Zlib.Preset.GroupAgreement

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Signature

namespace Group
variable {a b : Group} {xs ys : List Bytes}

theorem weakest (ok : a.Exact xs) :
    ∃ d ∈ xs, tag a.representative d = a.code := by
  have fits := (ok.2 a.code).mp (Nat.le_refl _)
  have bad : ¬(∀ d ∈ xs, a.code+1 ≤ tag a.representative d) :=
    fun all => Nat.not_succ_le_self _ ((ok.2 _).mpr ((star ok.1).mpr all))
  obtain ⟨d,fail⟩ := Classical.not_forall.mp bad
  have member : d ∈ xs := by
    by_cases h : d ∈ xs
    · exact h
    · exact (fail fun hit => (h hit).elim).elim
  have ge := fits _ ok.1 _ member
  have lt : ¬a.code+1 ≤ tag a.representative d := fun h => fail (fun _ => h)
  exact ⟨d,member,by omega⟩

theorem restrict (x : a.Exact xs) (y : b.Exact ys) (sub : xs ⊆ ys) : b.code ≤ a.code := by
  have all := (y.2 _).mp (Nat.le_refl b.code)
  exact (x.2 _).mpr fun _ ha _ hb => all _ (sub ha) _ (sub hb)

theorem independent (x : a.Exact xs) (y : b.Exact ys) (p : xs.Perm ys) :
    a.code = b.code :=
  Nat.le_antisymm (restrict y x (fun _ h => p.mem_iff.mpr h))
    (restrict x y (fun _ h => p.mem_iff.mp h))

theorem noLoss (x : a.Exact xs) : a.code < 11 := by
  obtain ⟨d,_,h⟩ := weakest x
  exact h ▸ size a.representative d

theorem refuses {q : Query} (x : a.Exact xs) (ok : q.Valid) (miss : a.code < q.demand) :
    ∃ d ∈ xs, ∃ body : Bytes, body.length ≤ q.raw+8 ∧
      Zlib.decode (some a.representative) q.credit (q.head.bytes++body) ≠
      Zlib.decode (some d) q.credit (q.head.bytes++body) := by
  obtain ⟨d,hit,h⟩ := weakest x
  have disagree : ¬ q.Agrees a.representative d := by
    rw [test ok,h];omega
  unfold Query.Agrees Compatible at disagree
  obtain ⟨body,no⟩ := Classical.not_forall.mp disagree
  have low : body.length ≤ q.raw+8 :=
    Nat.le_of_not_gt (fun gt => no (fun le => (Nat.not_le.mpr gt le).elim))
  exact ⟨d,hit,body,low,fun eq => no (fun _ => eq)⟩

end Group

end Signature

end RCompress.Zlib.Preset
