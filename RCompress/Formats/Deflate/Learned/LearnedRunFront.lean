import RCompress.Formats.Deflate.Learned.LearnedRunOptima

namespace RCompress.Deflate.Learned.Run
open LZ Wave Wave.Joint

def price (f : Bool) (k : Nat) : Price := (232-k,work f k)
def attainable (f : Bool) := BitPrice (book f) (query f) (query f).work.domain
def stored (f : Bool) := BytePrice (book f) (query f) (query f).work.domain

variable {f : Bool} {k j : Nat} {q : Price}

theorem actual (f : Bool) (ok : k ≤ 7) : attainable f (price f k) :=
  ⟨_,plan f k,source f ok,supported f ok⟩

theorem complete (ok : attainable f q) :
    ∃ k ≤ 7, q.1 = 232-k ∧ work f k ≤ q.2 := by
  obtain ⟨wire,ts,_,run⟩ := ok
  obtain ⟨le,charge,low⟩ := envelope run
  exact ⟨count ts,le,by omega,low⟩

theorem antichain (left : j ≤ 7) (right : k ≤ 7) (le : Under (price f j) (price f k)) :
    j = k := by
  simp only [Under,price,work] at le
  omega

theorem frontier :
    Project.Minimal (attainable f) q ↔ ∃ k ≤ 7, q = price f k := by
  constructor
  · rintro ⟨ok,minimal⟩
    obtain ⟨k,cap,eq,low⟩ := complete ok
    exact ⟨k,cap,(minimal _ (actual f cap) ⟨Nat.le_of_eq eq.symm,low⟩).symm⟩
  · rintro ⟨k,cap,rfl⟩
    refine ⟨actual f cap,?_⟩
    intro p ok le
    obtain ⟨j,small,eq,low⟩ := complete ok
    have best : Under (price f j) p := ⟨Nat.le_of_eq eq.symm,low⟩
    obtain rfl := antichain small cap (best.trans le)
    exact le.eq best

theorem aligned (ok : attainable f q) : (roundPrice q).1 = 29 := by
  obtain ⟨k,cap,eq,_⟩ := complete ok
  change (q.1+7)/8 = 29
  omega

theorem byte_frontier :
    Project.Minimal (stored f) q ↔ q = (29,1) := by
  have real : stored f (29,1) := by
    apply rounded.mpr
    refine ⟨price f 0,actual f (Nat.zero_le _),?_⟩
    cases f <;> rfl
  have least (p : Price) (hit : stored f p) : Under (29,1) p := by
    obtain ⟨z,yes,rfl⟩ := rounded.mp hit
    obtain ⟨k,_,_,low⟩ := complete yes
    exact ⟨Nat.le_of_eq (aligned yes).symm,Nat.le_trans (Nat.le_max_left ..) low⟩
  constructor
  · rintro ⟨yes,best⟩
    exact (best _ real (least q yes)).symm
  · rintro rfl
    exact ⟨real,fun p ok le => le.eq (least p ok)⟩

end RCompress.Deflate.Learned.Run
