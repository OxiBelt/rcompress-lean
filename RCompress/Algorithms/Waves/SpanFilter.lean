import RCompress.Algorithms.Waves.MatchFilter

namespace RCompress.LZ.Wave.Joint.Spans
open Direct

def Related (price : Nat → Nat) (w cap : Nat) (x y : Span) :=
  x.lo ≤ y.lo ∧ y.hi ≤ x.hi ∧ price x.distance ≤ price y.distance ∧
    Reaches w cap y.hi x.distance y.distance

variable {x y z : Span} {price : Nat → Nat} {w cap i d n : Nat} {a : Graph}

theorem shorten (ok : Reaches w cap y.hi x.distance y.distance) (le : n ≤ y.hi) :
    Reaches w cap n x.distance y.distance :=
  ⟨ok.1,by have := ok.2;omega⟩

theorem Related.trans (one : Related price w cap x y) (two : Related price w cap y z) :
    Related price w cap x z := by
  obtain ⟨a,b,c,u⟩ := one
  obtain ⟨e,f,g,v⟩ := two
  have short := shorten u f
  exact ⟨Nat.le_trans a e,Nat.le_trans f b,Nat.le_trans c g,
    Nat.le_trans v.1 short.1,Nat.le_trans v.2 short.2⟩

def order (price : Nat → Nat) (w cap : Nat) : Preference Span where
  le := Related price w cap
  dec := fun _ _ => by unfold Related;infer_instance
  refl _ := ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  trans := Related.trans

def allowed (a : Graph) (cap i : Nat) :=
  (a.candidates i).filter fun s => decide (s.distance ≤ cap)

def keep (price : Nat → Nat) (a : Graph) (w cap i : Nat) :=
  (order price w cap).prune (allowed a cap i)

def literals (a : Graph) (i : Nat) := (a.input[i]?).toList.map Token.lit

def edges (price : Nat → Nat) (a : Graph) (w cap i : Nat) :=
  literals a i ++ (keep price a w cap i).flatMap Span.tokens

def Consistent (price : Nat → Nat) (f : Bellman.Price) :=
  ∀ d e n, price d ≤ price e → f (.copy d n) ≤ f (.copy e n)

theorem matches_iff : a.Allowed i (.copy d n) ∧ fits cap (.copy d n) ↔
    ∃ s ∈ allowed a cap i, s.contains d n := by
  simp only [allowed,List.mem_filter,decide_eq_true_eq,fits,← Graph.span_iff,Span.contains]
  constructor
  · rintro ⟨⟨s,mem,rfl,len⟩,fit⟩
    exact ⟨s,⟨mem,fit⟩,rfl,len⟩
  · rintro ⟨s,⟨mem,fit⟩,rfl,len⟩
    exact ⟨⟨s,mem,rfl,len⟩,fit⟩

theorem lit {b : UInt8} : Token.lit b ∈ literals a i ↔ a.Allowed i (.lit b) := by
  simp only [literals,Graph.Allowed,literal,and_true]
  cases a.input[i]? <;> simp [eq_comm]

end RCompress.LZ.Wave.Joint.Spans

namespace RCompress.LZ.Wave.Joint.Spans

variable {price : Nat → Nat} {w cap i extra : Nat} {a : Graph} {t : Token}
    {f : Bellman.Price}

theorem usable (hit : t ∈ edges price a w cap i) : a.Allowed i t ∧ fits cap t := by
  rcases List.mem_append.mp hit with hasLiteral|cs
  · obtain ⟨b,mem,rfl⟩ := List.mem_map.mp hasLiteral
    exact ⟨lit.mp (List.mem_map.mpr ⟨b,mem,rfl⟩),rfl⟩
  obtain ⟨s,mem,has⟩ := List.mem_flatMap.mp cs
  have kept : s ∈ allowed a cap i := ((order price w cap).basic _).valid _ mem
  cases t with
  | lit => exact (Span.no_literal has).elim
  | copy => exact matches_iff.mpr ⟨s,kept,Span.mem.mp has⟩

theorem covers (prices : Consistent price f) (legal : a.Allowed i t) (room : fits cap t) :
    ∃ u ∈ edges price a w cap i, Replaces (Flat.tariff f extra) w cap u t := by
  cases t with
  | lit b => exact ⟨_,List.mem_append_left _ (lit.mpr legal),.refl ..⟩
  | copy d n =>
    obtain ⟨s,mem,eq,low,high⟩ := matches_iff.mp ⟨legal,room⟩
    obtain ⟨u,here,compare⟩ := ((order price w cap).basic _).covers s mem
    obtain ⟨lo,hi,cost,reaches⟩ := compare
    have has : u.contains u.distance n :=
      ⟨rfl,Nat.le_trans lo low,Nat.le_trans high hi⟩
    have selected : Token.copy u.distance n ∈ edges price a w cap i :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨u,here,Span.mem.mpr has⟩)
    have positive := (edge_copy.mp (usable selected).1.1).2.1
    have active := (edge_copy.mp legal.1).2.1
    subst d
    refine ⟨_,selected,rfl,(additive _ _).mpr (prices _ _ n cost),?_⟩
    intro z ok
    exact (shorten reaches high).profile positive active ok

def select (a : Graph) (w cap extra : Nat) (f : Bellman.Price)
    (price : Nat → Nat) (prices : Consistent price f) :
    Selector (Flat.tariff f extra) a w cap where
  edges := edges price a w cap
  allowed _ _ := usable
  covers _ _ := covers prices

end RCompress.LZ.Wave.Joint.Spans
