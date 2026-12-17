import RCompress.Formats.Brotli.Segmentation.VerifiedReachPass

namespace RCompress.Brotli.Segment

namespace Joint

/-- The independent graph prepends a byte, while front appends it. -/
def machine : Graph Tag := ⟨cap,code [],alphabet,fun x c =>
  join (prepend 4 x.1 (c/27)) (prepend 3 x.2 (c%27))⟩

theorem machineCode {ts : List Tag} (ok : Legal ts) : machine.code ts = code ts := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    obtain ⟨good,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨s,f⟩ := validTags rest
    obtain ⟨hs,hf⟩ := widths good
    have low : table 3 (ts.map Prod.snd) < 27 := validTable f
    change join (prepend 4 a.1 (machine.code ts / 27))
      (prepend 3 a.2 (machine.code ts % 27)) = _
    rw [ih rest]
    simp only [code,join,Nat.add_mul_div_left _ _ (by decide : 0 < 27),
      Nat.div_eq_of_lt low,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low,
      List.map_cons,prepend_eq hs s,prepend_eq hf f]

theorem inverseSearch (n : Nat) : machine.layer n = front n := by
  have h : ∀ ts, (∀ x ∈ ts, x ∈ machine.symbols) → machine.code ts < machine.bound :=
    fun ts ok => by rw [machineCode (ts := ts) ok];exact size ok
  apply Nat.eq_of_testBit_eq
  intro c
  apply Bool.eq_iff_iff.mpr
  rw [Graph.layer_iff _ h,frontier]
  constructor
  · rintro ⟨ts,ok,len,rfl⟩
    exact ⟨ts.map sample,by rw [List.length_map,len],(physical ok).trans (machineCode ok).symm⟩
  · rintro ⟨xs,len,rfl⟩
    exact ⟨xs.map tag,admissible xs,by rw [List.length_map,len],machineCode (admissible xs)⟩

theorem allSearch (n : Nat) : machine.through n = cumulative n := by
  induction n with
  | zero => exact inverseSearch _
  | succ n ih => rw [Graph.through,ih,inverseSearch,cumulative]

end Joint

end RCompress.Brotli.Segment
