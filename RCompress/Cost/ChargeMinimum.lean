import RCompress.Experiments.ChargePairs

namespace RCompress.Container.Access.Prefix

theorem need {P : Row → Prop} {k : Nat} {b : Bool}
    (yes : ∀ n, P (row b n)) (ok : Solves P k) :
    common b < k := by
  obtain ⟨size,same⟩ := pair b
  apply Nat.lt_of_not_ge
  intro le
  have shorter : (wire b 0).take k = (wire b (2^56)).take k := by
    simpa only [List.take_take,Nat.min_eq_left le] using congrArg (List.take k) same
  exact conflict (interpreted b 0 (Or.inl rfl)) (interpreted b _ (Or.inr rfl)) (yes _) (yes _)
    size shorter (by rw [cost,cost];decide) ok

theorem minimum {k : Nat} : Solves (fun _ => True) k ↔ 38 ≤ k :=
  ⟨fun ok => need (b := false) (fun _ => trivial) ok,enough all⟩

theorem minimum_raw {k : Nat} :
    Solves (fun r => r.header.codec = .raw) k ↔ 27 ≤ k :=
  ⟨fun ok => need (b := true) (fun _ => rfl) ok,enough raw⟩

end RCompress.Container.Access.Prefix
