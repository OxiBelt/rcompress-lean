import RCompress.Formats.Deflate.Learned.LearnedRunGrowth

namespace RCompress.Deflate.Learned.Run
open LZ Wave Wave.Joint

def possible (f : Bool) (w : Nat) :=
  BitPrice (book f) (atWidth f w) (atWidth f w).work.domain

def physicalBytes (f : Bool) (w : Nat) :=
  BytePrice (book f) (atWidth f w) (atWidth f w).work.domain

variable {w k : Nat} {f : Bool} {p : Price}

theorem exists_score (f : Bool) (wide : 0 < w) (ok : k ≤ 7) :
    possible f w (score f w k) :=
  ⟨_,_,(generated f w ok).1,attain wide f ok⟩

theorem dominated (wide : 0 < w) (ok : possible f w p) :
    ∃ k ≤ 7, p.1 = 232-k ∧ Under (score f w k) p := by
  obtain ⟨wire,ts,_,valid⟩ := ok
  obtain ⟨cap,fee,low⟩ := necessary wide valid
  exact ⟨count ts,cap,by omega,show 232-count ts ≤ p.1 by omega,(floor_iff wide).mpr low⟩

theorem all_widths (two : 2 ≤ w) :
    Project.Minimal (possible f w) p ↔ ∃ k ≤ 7, p = score f w k := by
  have wide : 0 < w := by omega
  constructor
  · rintro ⟨real,best⟩
    obtain ⟨k,ok,_,le⟩ := dominated wide real
    exact ⟨k,ok,(best _ (exists_score f wide ok) le).symm⟩
  · rintro ⟨k,ok,rfl⟩
    refine ⟨exists_score f wide ok,?_⟩
    intro q real le
    obtain ⟨j,bound,_,low⟩ := dominated wide real
    obtain rfl := unique f two bound ok (low.trans le)
    exact le.eq low

theorem scalar :
    Project.Minimal (possible f 1) p ↔ p = (225,size f) := by
  have live := exists_score f (w := 1) (k := 7) (by decide) (Nat.le_refl _)
  rw [score,single f (Nat.le_refl _)] at live
  have best (q : Price) (ok : possible f 1 q) : Under (225,size f) q := by
    obtain ⟨j,limit,eq,le⟩ := dominated (by decide) ok
    rw [score,single f limit] at le
    exact ⟨show 225 ≤ q.1 by omega,le.2⟩
  constructor
  · rintro ⟨ok,minimal⟩
    exact (minimal _ live (best _ ok)).symm
  · rintro rfl
    exact ⟨live,fun q ok le => le.eq (best q ok)⟩

theorem byte_size (wide : 0 < w) (ok : possible f w p) :
    (roundPrice p).1 = 29 := by
  obtain ⟨k,cap,eq,_⟩ := dominated wide ok
  change (p.1+7)/8 = 29
  omega

theorem bytes (wide : 0 < w) :
    Project.Minimal (physicalBytes f w) p ↔ p = (29,floor f w 0) := by
  have real : physicalBytes f w (29,floor f w 0) :=
    rounded.mpr ⟨score f w 0,exists_score f wide (Nat.zero_le 7),
      Prod.ext (byte_size wide (exists_score f wide (Nat.zero_le 7))) rfl⟩
  have least (q : Price) (ok : physicalBytes f w q) : Under (29,floor f w 0) q := by
    obtain ⟨z,hit,rfl⟩ := rounded.mp ok
    obtain ⟨j,_,_,le⟩ := dominated wide hit
    refine ⟨Nat.le_of_eq (byte_size wide hit).symm,?_⟩
    apply Nat.le_trans _ le.2
    change floor f w 0 ≤ floor f w j
    have enough : Fits f w j (floor f w j) := (floor_iff wide).mp (Nat.le_refl _)
    obtain ⟨count,lanes⟩ := enough
    rw [floor_iff wide,Fits,Nat.zero_mul]
    omega
  constructor
  · rintro ⟨yes,best⟩
    exact (best _ real (least _ yes)).symm
  · rintro rfl
    exact ⟨real,fun q ok le => le.eq (least _ ok)⟩

end RCompress.Deflate.Learned.Run
