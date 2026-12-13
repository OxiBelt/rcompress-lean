import RCompress.Algorithms.Demand.DemandSeals

namespace RCompress.LZ.Demand

variable {α β : Type} {f : Bytes → α} {g : Bytes → β}

def bothUpdates (u : Updates α) (v : Updates β) : Updates (α × β) where
  literal a b := (u.literal a.1 b,v.literal a.2 b)
  copy d n x y z :=
    (u.copy d n x.1 y.1 z.1,v.copy d n x.2 y.2 z.2)

def bothModes (a : Restore α) (b : Restore β) : Restore (α × β) where
  width := min a.width b.width
  apply d r p s := (a.apply d r p.1 s.1,b.apply d r p.2 s.2)

def join (f : Bytes → α) (g : Bytes → β) (h : Bytes) := (f h,g h)

theorem pairRule {u : Updates α} {v : Updates β} (a : Preserves u f) (b : Preserves v g) :
    Preserves (bothUpdates u v) (join f g) :=
  ⟨fun h x => Prod.ext (a.literal h x) (b.literal h x),
   fun h x n pos => Prod.ext (a.copy h x n pos) (b.copy h x n pos)⟩

theorem pairValid {a : Restore α} {b : Restore β} (x : a.Valid f) (y : b.Valid g) :
    (bothModes a b).Valid (join f g) := by
  intro h xs r lo hi cap
  have bound : xs.length ≤ min a.width b.width := cap
  obtain ⟨left,right⟩ := Nat.le_min.mp bound
  exact Prod.ext (x h xs r lo hi left) (y h xs r lo hi right)

abbrev Duo := CRC.Word × Adler.Pair

def combined := join (CRC.run CRC.init) (Adler.run Adler.start)

def Summary.project (z : Summary Duo) :=
  let left : Summary CRC.Word := ⟨z.length,z.before.1,z.after.1⟩
  let right : Summary Adler.Pair := ⟨z.length,z.before.2,z.after.2⟩
  (z.length,left.crc,right.adler)

def joint (p : Limits) (h : Bytes) (k : Nat) (ts : List Token) :=
  (run p (bothUpdates crcOps (Adler.emitter false)) (bothModes reflected paired)
    (CRC.init,Adler.start) h k ts).map Summary.project

theorem project (h xs : Bytes) :
    (meaning combined h xs).project = (xs.length,CRC.digest xs,Adler.digest xs) :=
  Prod.ext rfl (Prod.ext (crc_eq h xs) (adler_eq h xs))

variable {p : Limits} {k n c a : Nat} {h : Bytes} {ts : List Token}

theorem joint_iff :
    joint p h k ts = some (n,c,a) ↔
    ∃ xs, Expands p h ts xs ∧ xs.length ≤ k ∧ xs.length = n ∧
      CRC.digest xs = c ∧ Adler.digest xs = a := by
  have valid (z : Summary Duo) := run_iff (p := p) (h := h) (ts := ts) (k := k)
    (pairRule crcRule (Adler.verified false)) (pairValid (reflected_ok CRC.init) paired_ok)
    (answer := z)
  rw [joint,Option.map_eq_some_iff]
  constructor
  · rintro ⟨z,hit,eq⟩
    obtain ⟨x,run,le,rfl⟩ := (valid z).mp hit
    rw [← combined,project,Prod.mk.injEq,Prod.mk.injEq] at eq
    exact ⟨x,run,le,eq⟩
  · rintro ⟨x,run,le,rfl,rfl,rfl⟩
    exact ⟨_,(valid (meaning combined h x)).mpr ⟨x,run,le,rfl⟩,project _ _⟩

theorem fusion (policy : Policy) (recover : Bool) :
    joint p h k ts = some (n,c,a) ↔
      crc policy p h k ts = some (n,c) ∧ adler recover p h k ts = some (n,a) := by
  rw [joint_iff,crc_iff,adler_iff]
  constructor
  · rintro ⟨xs,ok,le,len,x,y⟩
    exact ⟨⟨_,ok,le,len,x⟩,⟨_,ok,le,len,y⟩⟩
  · rintro ⟨⟨xs,ok,le,len,x⟩,⟨ys,other,_,_,y⟩⟩
    exact ⟨xs,ok,le,len,x,by rwa [ok.unique other]⟩

end RCompress.LZ.Demand
