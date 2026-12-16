import RCompress.Formats.Zstd.Reverse.RepricedSet

namespace RCompress.Zstd.Backward.Post.Gap
open LZ Wave Wave.Joint RCompress.Zstd.Joined

def source : Bytes := [0,2,1,2,0,2,1,2,2,1,2,2,2,2,2]
def r := Joined.Request.full source 13 8
def head := source.take 4 |>.map Token.lit
def fast := head ++ [.copy 4 4,.copy 7 3,.copy 1 4]
def small := head ++ [.copy 4 4,.copy 3 4,.copy 1 3]

def test (ts : List Token) :=
  (assignments initial (asks 0 ts)).all fun z =>
    let n := Floor.measure ts z.1
    decide (13 ≤ n ∧ (n = 13 → 14 ≤ Stored.measured ts ∧ 4 ≤ cost r ts))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem census : (LZ.enumerate Group.limits [] source).all test := by decide +kernel

theorem width : 0 < r.width := by decide
theorem room : r.source.length ≤ 131072 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem facts : Expands Group.limits [] fast source ∧ Expands Group.limits [] small source ∧
    Realizes initial (asks 0 small) [2,3,2] ⟨1,3,4⟩ ∧
    (Stored.body fast).length = 14 ∧ cost r fast = 3 ∧
    (Stored.body small).length = 14 ∧ cost r small = 4 ∧
    (Search.serialize small [2,3,2]).length = 13 ∧
    (selectBlock true source).bytes.length = 18 := by
  rw [← LZ.decode_iff,← LZ.decode_iff,← assignments_iff]
  decide +kernel

theorem min {ts : List Token} {vs : List Nat} {t : Repeats}
    (legal : Expands Group.limits [] ts source) (ok : Realizes initial (asks 0 ts) vs t) :
    13 ≤ (Search.serialize ts vs).length ∧
      ((Search.serialize ts vs).length = 13 → 14 ≤ (Stored.body ts).length ∧ 4 ≤ cost r ts) := by
  have every := List.all_eq_true.mp census _ (LZ.mem_enumerate.mpr legal)
  rw [← Floor.measured legal ok room,← Stored.stored legal room]
  exact of_decide_eq_true (List.all_eq_true.mp every _ (assignments_iff.mpr ok))

theorem direct {ts : List Token} (legal : Expands Group.limits [] ts source) :
    Scheduled r ts (cost r ts) :=
  minimum width (membership.mpr ⟨legal,Rebase.window legal⟩)

theorem first : Stored.Physical r (14,3) := by
  have run := direct facts.1
  rw [facts.2.2.2.2.1] at run
  exact ⟨fast,facts.1,facts.2.2.2.1,run⟩

theorem second : Search.Physical (Search.Wire.fresh r) r.work.domain (13,4) := by
  have run := direct facts.2.1
  rw [facts.2.2.2.2.2.2.1] at run
  exact ⟨small,facts.2.1,_,_,facts.2.2.1,facts.2.2.2.2.2.2.2.1,run⟩

theorem lost {p : Price} (ok : Repriced r p) : 14 ≤ p.1 := by
  obtain ⟨ts,⟨legal,n,plan,best⟩,vs,t,live,len,_⟩ := ok
  have h := min legal live
  rw [len] at h
  by_cases eq : p.1 = 13
  · have ⟨old,slow⟩ := h.2 eq
    have le := Nat.le_trans slow (lower width legal plan).2
    have same := best.2 _ first ⟨old,show 3 ≤ n by omega⟩
    have bad : 3 = n := congrArg Prod.snd same
    omega
  · omega

theorem block (s : Search.Solver) :
    (22,4) ∈ (Search.Wire.options s (Search.Wire.fresh r)).map (Search.Wire.framed r) := by
  rw [Search.Wire.frame_frontier width room ⟨Nat.le_refl _,Nat.le_refl _⟩]
  refine ⟨⟨(16,4),.inr ⟨_,second,by decide,rfl⟩,rfl⟩,?_⟩
  rintro _ ⟨q,ok,rfl⟩ le
  have small : q.1 ≤ 16 := Nat.le_of_add_le_add_left le.1
  rcases ok with ⟨_,plain,_,len,_⟩|⟨u,physical,_,rfl⟩
  · have high := select_min plain true
    have eq : (selectBlock true (Search.Wire.fresh r).task.source).bytes.length = 18 := facts.2.2.2.2.2.2.2.2
    omega
  · obtain ⟨ts,legal,vs,t,real,bytes,plan⟩ := physical
    have h := min legal real
    rw [bytes] at h
    have eq : u.1 = 13 := by simp only at small;omega
    exact le.eq ⟨Nat.add_le_add_left (Nat.add_le_add_left h.1 3) 6,
      Nat.le_trans (h.2 eq).2 (lower width legal plan).2⟩

/-- Even allowing any plain escape, no retained parse can meet
    the shorter frame price under this fixed envelope. -/
theorem separation (s : Search.Solver) :
    (22,4) ∈ (Search.Wire.options s (Search.Wire.fresh r)).map (Search.Wire.framed r) ∧
    (∀ p ∈ frontierAfter r, 23 ≤ 9+p.1) ∧
    (∀ b, Plain b source → 24 ≤ 6+b.bytes.length) := by
  refine ⟨block s,?_,?_⟩
  · intro p hit
    have low := lost ((Post.exact width room).mp hit).1
    omega
  · intro b ok
    have lower := select_min ok true
    rw [facts.2.2.2.2.2.2.2.2] at lower
    omega

end RCompress.Zstd.Backward.Post.Gap
