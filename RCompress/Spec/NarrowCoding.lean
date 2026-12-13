import RCompress.Formats.Brotli.BoundCoding

namespace RCompress.Brotli.Narrow
open Wire Bounded

def Fits (p : Distances) (c : Code) :=
  ∀ i, c.Active i → p.large = true → p.afterDirect ≤ i →
    p.fromExtra i (2^(p.bits i)-1) ≤ 2^31-4

def Safe (c : Coding) := ∀ book ∈ c.distances.toList, Fits c.params book

variable {p : Distances} {c : Code} {cs : List Code} {xs rest : Bits} {n k : Nat}

theorem narrow_ok (lim : c.Limited p.alphabet) : allowed p 31 c ↔ Fits p c := by
  cases e : p.large with
  | false => simp [allowed,Fits,e]
  | true =>
    simp only [allowed,e,Bool.not_true,Bool.false_or,List.all_eq_true,List.mem_range,
      Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_eq_eq_not,Bool.not_true,
      Bool.eq_false_iff,ne_eq,active_iff,Distances.legalAt]
    constructor
    · intro passed i live _ hi
      have ok := (passed i (lim i live)).resolve_right (fun h => h live)
      exact (ok.2.resolve_left (by simp)).resolve_left (Nat.not_lt_of_ge hi)
    · intro safe i low
      by_cases active : c.Active i
      · by_cases direct : i < p.afterDirect
        · exact .inl ⟨low,.inr (.inl direct)⟩
        · exact .inl ⟨low,.inr (.inr (safe i active e (by omega)))⟩
      · exact .inr active

theorem wider (hit : allowed p 31 c) : allowed p 63 c := by
  by_cases normal : p.large = false
  · simp [allowed,normal]
  have large : p.large = true := by cases e : p.large <;> simp_all
  simp only [allowed,large,Bool.not_true,Bool.false_or,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,decide_eq_true_eq,Distances.legalAt] at hit ⊢
  intro i small
  rcases hit i small with ⟨lo,a|a|a⟩|off
  · exact .inl ⟨lo,.inl a⟩
  · exact .inl ⟨lo,.inr (.inl a)⟩
  · exact .inl ⟨lo,.inr (.inr (by omega))⟩
  · exact .inr off

theorem bounded_list (hit : (Grammar.many (prefixCode n) k).run xs = some (cs,rest)) :
    ∀ code ∈ cs, code.Limited n := by
  induction k generalizing xs cs with
  | zero => cases hit;simp
  | succ k ih =>
    rw [Grammar.many,Grammar.run_bind] at hit
    obtain ⟨⟨a,tail⟩,head,more⟩ := Option.bind_eq_some_iff.mp hit
    dsimp only at more
    rw [Grammar.run_bind] at more
    obtain ⟨⟨bs,z⟩,next,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    exact List.forall_mem_cons.mpr ⟨prefix_limited head,ih next⟩

theorem full_iff :
    (fused p 31 n).run xs = some (cs,rest) ↔
      (fused p 63 n).run xs = some (cs,rest) ∧ ∀ c ∈ cs, Fits p c := by
  rw [fused_iff,fused_iff,List.all_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨hit,ok⟩
    exact ⟨⟨hit,fun i mem => wider (ok _ mem)⟩,
      fun i mem => (narrow_ok (bounded_list hit _ mem)).mp (ok _ mem)⟩
  · rintro ⟨⟨hit,_⟩,safe⟩
    exact ⟨hit,fun i mem => (narrow_ok (bounded_list hit _ mem)).mpr (safe _ mem)⟩

def Restricts {α : Type} (a b : Grammar α) (ok : α → Prop) :=
  ∀ xs v rest, a.run xs = some (v,rest) ↔ b.run xs = some (v,rest) ∧ ok v

theorem before {α β : Type} {g : Grammar β} {a b : β → Grammar α} {ok : α → Prop}
    (same : ∀ i, Restricts (a i) (b i) ok) :
    Restricts (g >>= a) (g >>= b) ok := by
  intro data v tail
  rw [Grammar.run_bind,Grammar.run_bind]
  cases g.run data with
  | none => simp
  | some pair => cases pair;exact same _ _ _ _

theorem published {α : Type} (p : Distances) (n : Nat) (out : List Code → α)
    (ok : α → Prop) (eq : ∀ cs, ok (out cs) ↔ ∀ c ∈ cs, Fits p c) :
    Restricts (publish p 31 n out) (publish p 63 n out) ok := by
  intro data v tail
  rw [publish,publish,Grammar.run_bind,Grammar.run_bind]
  constructor
  · intro hit
    obtain ⟨⟨cs,left⟩,read,done⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨next,fit⟩ := full_iff.mp read
    cases done
    exact ⟨Option.bind_eq_some_iff.mpr ⟨_,next,rfl⟩,(eq cs).mpr fit⟩
  · rintro ⟨hit,fit⟩
    obtain ⟨⟨cs,left⟩,read,done⟩ := Option.bind_eq_some_iff.mp hit
    cases done
    exact Option.bind_eq_some_iff.mpr ⟨(cs,tail),full_iff.mpr ⟨read,(eq cs).mp fit⟩,rfl⟩

theorem coding_iff (large : Bool) :
    Restricts (codingAt 31 large) (coding large) (fun x => Safe x.2) := by
  rw [wide_eq]
  unfold wide codingAt
  repeat' (apply before;intro)
  apply published
  intro cs
  simp [Safe]

end RCompress.Brotli.Narrow
