import RCompress.Formats.Deflate.JointEdgeScan

namespace RCompress.Deflate.JointFixed.Calendar
open LZ

structure State where
  live : Buckets.Bank
  tokens : List Token
  deriving Repr

def emit (n : Nat) (bank : Buckets.Bank) :=
  (bank.toList.filterMap id).map (fun d => Token.copy d n)

def run (w top : Nat) (q : Table) : Nat → State
  | 0 => ⟨Buckets.build w [],[]⟩
  | k+1 =>
    let old := run w top q k
    let n := top-k
    let next := (read q n).foldl (Buckets.put w) old.live
    ⟨next,emit n next ++ old.tokens⟩

/-- Reference activation order, unused by the actual scan. -/
def active (top : Nat) (q : Table) : Nat → List Nat
  | 0 => []
  | k+1 => active top q k ++ read q (top-k)

theorem bank (w top : Nat) (q : Table) (k : Nat) :
    (run w top q k).live = Buckets.build w (active top q k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run,active,Buckets.build,List.foldl_append]
    simp only [ih,Buckets.build]

variable {ss : List Span} {w top d k : Nat}

theorem eligible (limit : ∀ s ∈ ss, s.hi ≤ top) (fit : k ≤ top+1) :
    d ∈ active top (build top ss) k ↔
      ∃ s ∈ ss, top+1 ≤ s.hi+k ∧ s.distance = d := by
  induction k with
  | zero =>
    constructor
    · intro h;contradiction
    · rintro ⟨s,hit,le,_⟩;have := limit s hit;omega
  | succ k ih =>
    rw [active,List.mem_append,member (Nat.sub_le top k),ih (by omega)]
    constructor
    · rintro (⟨s,hit,high,eq⟩|⟨s,hit,high,eq⟩)
      · exact ⟨s,hit,by omega,eq⟩
      · exact ⟨s,hit,by omega,eq⟩
    · rintro ⟨s,hit,high,eq⟩
      by_cases past : top+1 ≤ s.hi+k
      · exact .inl ⟨s,hit,past,eq⟩
      · exact .inr ⟨s,hit,by omega,eq⟩

end RCompress.Deflate.JointFixed.Calendar

namespace RCompress.Deflate.JointFixed.Calendar
open LZ

variable {w n top d k : Nat} {q : Table} {t : Token}

def group (w top : Nat) (q : Table) (n : Nat) :=
  Buckets.select w (active top q (top+1-n))

theorem emitted (fit : k ≤ top+1) :
    t ∈ (run w top q k).tokens ↔ ∃ n, n ≤ top ∧ top+1 ≤ n+k ∧
      ∃ d ∈ group w top q n, Token.copy d n = t := by
  induction k with
  | zero =>
    constructor
    · intro mem;contradiction
    · rintro ⟨n,le,hi,_⟩;omega
  | succ k ih =>
    rw [run]
    dsimp only
    rw [bank]
    have same : (read q (top-k)).foldl (Buckets.put w) (Buckets.build w (active top q k)) =
        Buckets.build w (active top q (k+1)) := by
      rw [active,Buckets.build,Buckets.build,List.foldl_append]
    rw [same,List.mem_append,emit,List.mem_map,ih (by omega)]
    constructor
    · rintro (⟨d,hit,eq⟩|⟨n,l,h,got⟩)
      · refine ⟨top-k,by omega,by omega,d,?_,eq⟩
        rwa [group,show top+1-(top-k) = k+1 by omega]
      · exact ⟨n,l,by omega,got⟩
    · rintro ⟨n,l,h,got⟩
      by_cases seen : top+1 ≤ n+k
      · exact .inr ⟨n,l,seen,got⟩
      · left
        obtain rfl := show n = top-k by omega
        rwa [group,show top+1-(top-k) = k+1 by omega] at got

def copies (w top : Nat) (ss : List Span) :=
  (run w top (build top ss) (top-2)).tokens

theorem copies_iff {ss : List Span} :
    t ∈ copies w top ss ↔ ∃ n, 3 ≤ n ∧ n ≤ top ∧
      ∃ d ∈ group w top (build top ss) n, Token.copy d n = t := by
  rw [copies,emitted (by omega : top-2 ≤ top+1)]
  constructor
  · rintro ⟨n,a,b,c⟩;exact ⟨n,by omega,a,c⟩
  · rintro ⟨n,a,b,c⟩;exact ⟨n,b,by omega,c⟩

end RCompress.Deflate.JointFixed.Calendar
