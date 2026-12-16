import RCompress.Formats.Zstd.Joint.HeaderEnvelope
import RCompress.Formats.Zstd.Joint.AdmittedFrontier

namespace RCompress.Zstd.Joined.Stored.Gap
open LZ Wave Joint Stored.Wire

abbrev Old := Solution Late Unit

def revised (r : Request) (x : Old) : Price :=
  if (body x.tokens).length < (selectBlock true r.source).payload.length then
    (3+(body x.tokens).length,x.price.2)
  else fee r .plain

def choices (r : Request) (xs : List Old) :=
  fee r .plain :: xs.map (revised r)

variable {r : Request} {xs : List Old} {x : Old} {p : Price}

theorem fallback (wide : 0 < r.width) (small : r.source.length ≤ 131072) :
    Available r (fee r .plain) :=
  Wire.valid (s := Compact.boxes) wide small List.mem_cons_self

theorem revise (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (live : Real machine.tariff r.work.domain r.width r.work.cap x) :
    Available r (revised r x) ∧
    (revised r x).1 = 3 + min (selectBlock true r.source).payload.length (body x.tokens).length ∧
    (revised r x).2 ≤ x.price.2 := by
  have source : Expands Group.limits [] x.tokens r.source := live.1
  obtain ⟨_,_,_,prog,legal,eq⟩ := live
  have physical : Physical r ((body x.tokens).length,x.price.2) :=
    ⟨_,source,rfl,_,prog,_,legal,eq⟩
  rw [revised]
  split
  next better =>
    have upper := select_no_larger true r.source
    rw [Block.length] at upper
    exact ⟨.inr ⟨_,physical,by dsimp;omega,rfl⟩,
      by rw [Nat.min_eq_right (Nat.le_of_lt better)],Nat.le_refl _⟩
  next no =>
    refine ⟨fallback wide small,?_,plain_low (q := ((body x.tokens).length,x.price.2)) physical⟩
    rw [Nat.min_eq_left (Nat.le_of_not_gt no),fee,Block.length]

def Approx (d : Nat) (a b : Price) := a.1 ≤ b.1 + d ∧ a.2 ≤ b.2

theorem bounded (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (ok : Answer machine.tariff r.work.domain r.width r.work.cap xs)
    (q : Price) (available : Available r q) :
    ∃ p ∈ choices r xs, Approx (penalty r.source.length) p q := by
  rcases available with ⟨b,raw,_,bytes,us,cut,number⟩|⟨z,physical,_,rfl⟩
  · refine ⟨_,List.mem_cons_self,?_,?_⟩
    · have := select_min raw true
      rw [fee];dsimp;omega
    · exact Nat.le_trans (Direct.lower cut) (Nat.le_of_eq number)
  obtain ⟨ts,source,size,exec⟩ := physical
  have attained : Attained machine.tariff r.work.domain r.width r.work.cap
      (BitPath.score ts,z.2) := ⟨_,source,exact_price.mpr rfl,exec⟩
  obtain ⟨y,hit,score,price⟩ := ok.covers _ attained
  have live := ok.valid y hit
  have cost : BitPath.score y.tokens = y.price.1 := exact_price.mp
    ⟨_,live.2.1,live.2.2.1⟩
  have cheap : BitPath.score y.tokens ≤ BitPath.score ts :=
    Nat.le_trans (Nat.le_of_eq cost) score
  have before := transfer (v := r.source) live.1 source small cheap
  have ⟨_,bytes,low⟩ := revise wide small live
  refine ⟨revised r y,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hit,rfl⟩),
    ?_,Nat.le_trans low price⟩
  dsimp only at before ⊢
  omega

theorem real (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (ok : Answer machine.tariff r.work.domain r.width r.work.cap xs)
    (hit : p ∈ choices r xs) : Available r p := by
  rcases List.mem_cons.mp hit with eq|mem
  · subst p;exact fallback wide small
  obtain ⟨y,seen,rfl⟩ := List.mem_map.mp mem
  exact (revise wide small (ok.valid _ seen)).1

end RCompress.Zstd.Joined.Stored.Gap
