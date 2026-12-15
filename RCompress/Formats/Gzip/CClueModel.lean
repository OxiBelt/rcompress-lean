import RCompress.Formats.Gzip.HeaderStates

namespace RCompress.Gzip.Resume.Language

def Phase.minimum : Phase → Nat
  | .strings m => m
  | .low m => 2+m
  | .high m lo => 1+lo.toNat+m

def Body.minimum (q : Body) := q.skip + q.stage.minimum + if q.crc.isSome then 2 else 0
def Body.short (q : Body) : Bytes := List.replicate (q.skip+q.stage.minimum) 0

def Body.probe (q : Body) := q.short ++ tag (advance q.crc q.short)

theorem words_nil (n : Nat) : Words n (List.replicate n 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ];exact ⟨[],_,by simp,ih,rfl⟩

theorem minimal_words {m : Nat} {ys : Bytes} (ok : Words m ys) : m ≤ ys.length := by
  induction m generalizing ys with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    obtain ⟨word,tail,_,t,rfl⟩ := ok
    rw [List.length_append,List.length_cons]
    have := ih t
    omega

theorem padding (n m : Nat) : cut n (Words m) (List.replicate (n+m) 0) :=
  ⟨List.replicate n 0,_,List.length_replicate,words_nil m,List.replicate_append_replicate.symm⟩

theorem high_word (m : Nat) (lo : UInt8) :
    withLow m lo (List.replicate (1+lo.toNat+m) 0) := by
  rw [show 1+lo.toNat+m = lo.toNat+m+1 by omega,List.replicate_succ]
  refine ⟨0,_,?_,rfl⟩
  rw [size,show (0:UInt8).toNat = 0 by rfl,Nat.mul_zero,Nat.add_zero]
  exact padding ..

theorem shortest (s : Phase) : s.Lang (List.replicate s.minimum 0) := by
  cases s with
  | strings m => exact words_nil m
  | high m l => exact high_word m l
  | low m =>
    have eq : (Phase.low m).minimum = (1+(0:UInt8).toNat+m)+1 := by
      rw [Phase.minimum,show (0:UInt8).toNat = 0 by rfl];omega
    rw [eq,List.replicate_succ]
    exact ⟨0,_,high_word _ _,rfl⟩

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language

theorem high_minimum {lo : UInt8} {m : Nat} {xs : Bytes} (h : withLow m lo xs) :
    1+lo.toNat+m ≤ xs.length := by
  obtain ⟨hi,_,⟨data,word,sz,ok,rfl⟩,rfl⟩ := h
  have := minimal_words ok
  rw [List.length_cons,List.length_append,sz,size];omega

theorem floor {s : Phase} {xs : Bytes} (h : s.Lang xs) : s.minimum ≤ xs.length := by
  cases s with
  | strings m => exact minimal_words h
  | high m lo => exact high_minimum h
  | low m =>
    obtain ⟨l,_,h,rfl⟩ := h
    have := high_minimum h
    rw [List.length_cons,Phase.minimum];omega

theorem field_size (s : Stamp) : (tag s).length = if s.isSome then 2 else 0 := by
  cases s with
  | none => rfl
  | some s => exact Wire.little_length ..

theorem advances (s : Stamp) (xs : Bytes) : (advance s xs).isSome = s.isSome := by
  cases s <;> rfl

variable {q r : Body}

theorem fits (q : Body) : q.Raw q.short :=
  ⟨List.replicate q.skip 0,_,List.length_replicate,shortest _,List.replicate_append_replicate.symm⟩

theorem done (q : Body) : q.Accept q.probe := ⟨_,fits q,rfl⟩

theorem precise (q : Body) : q.probe.length = q.minimum := by
  rw [Body.probe,List.length_append,field_size,advances,Body.short,List.length_replicate]
  rfl

theorem least {xs : Bytes} (accept : q.Accept xs) : q.minimum ≤ xs.length := by
  obtain ⟨_,⟨a,b,len,valid,rfl⟩,rfl⟩ := accept
  have := floor valid
  rw [List.length_append,field_size,advances,List.length_append,len,Body.minimum]
  omega

def Same (q r : Body) := ∀ xs, q.Accept xs ↔ r.Accept xs

theorem prices (same : Same q r) : q.minimum = r.minimum :=
  Nat.le_antisymm (Nat.le_trans (least ((same _).mpr (done r))) (Nat.le_of_eq (precise r)))
    (Nat.le_trans (least ((same _).mp (done q))) (Nat.le_of_eq (precise q)))

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language

variable {q r : Body}

theorem Same.reverse (h : Same q r) : Same r q := fun xs => (h xs).symm

theorem Same.closed (same : Same q r) (finish : q.boundary) : r.boundary := by
  apply Classical.byContradiction
  intro ongoing
  have first (b : UInt8) : b :: (r.next b).probe = tag q.crc :=
    (boundary_only finish _).mp ((same _).mpr ((next_iff ongoing ..).mpr (done _)))
  have bad := (first 0).trans (first 1).symm
  exact (by decide : (0:UInt8) ≠ 1) (List.cons.inj bad).1

theorem Same.live (same : Same q r) (h : ¬q.boundary) : ¬r.boundary :=
  fun eq => h (same.reverse.closed eq)

theorem Same.next (same : Same q r) (h : ¬q.boundary) (b : UInt8) :
    Same (q.next b) (r.next b) := by
  intro xs
  rw [← next_iff h,← next_iff (same.live h),same]

def Phase.level : Phase → Nat
  | .strings _ => 0
  | .low _ => 2
  | .high .. => 1

def Body.level (q : Body) := q.stage.level*256+q.skip

def Body.kind (q : Body) := if q.skip = 0 then q.stage.level+1 else 0

def Body.signature (q : Body) :=
  ((q.next 1).minimum - (q.next 0).minimum,
   (q.next 2).minimum - (q.next 0).minimum)

theorem Same.response (same : Same q r) (h : ¬q.boundary) : q.signature = r.signature := by
  rw [Body.signature,Body.signature,prices (same.next h 0),prices (same.next h 1),prices (same.next h 2)]

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language

def classify (s : Nat × Nat) :=
  if s.1 = 0 then 0 else if s.1 = 256 then 2 else if s.2 = 2 then 3 else 1

theorem answer (q : Body) (h : ¬ q.boundary) : classify q.signature = q.kind := by
  obtain ⟨n,stage,c⟩ := q
  cases n with
  | succ n =>
    simp [classify,Body.signature,Body.minimum,Body.kind,Body.next,advances]
  | zero =>
    cases stage with
    | strings m =>
      cases m with
      | zero => exact False.elim (h ⟨rfl,rfl⟩)
      | succ m =>
        simp [classify,Body.signature,Body.minimum,Body.kind,Body.next,advances,Phase.next,
          Phase.minimum,Phase.level]
        grind
    | high m lo =>
      simp [classify,Body.signature,Body.minimum,Body.kind,Body.next,advances,Phase.next,
        Phase.minimum,Phase.level,size]
      grind
    | low m =>
      simp [classify,Body.signature,Body.minimum,Body.kind,Body.next,advances,Phase.next,
        Phase.minimum,Phase.level]
      grind

theorem Same.kind_eq {q r : Body} (same : Same q r) (openQ : ¬q.boundary) :
    q.kind = r.kind := by
  rw [← answer q openQ,← answer r (same.live openQ),same.response openQ]

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language

def Alike (q r : Body) :=
  q.skip = r.skip ∧ q.stage = r.stage ∧ q.crc.isSome = r.crc.isSome

theorem stamps {q r : Body} (eq : Same q r) (pre : q.skip = r.skip)
    (stage : q.stage = r.stage) : Alike q r := by
  have h := prices eq
  rw [Body.minimum,Body.minimum,pre,stage] at h
  exact ⟨pre,stage,by split at h <;> split at h <;> simp_all⟩

theorem skeleton {q r : Body} (same : Same q r) (qSmall : q.stage.m ≤ 2)
    (rSmall : r.stage.m ≤ 2) : Alike q r := by
  suffices enough : ∀ k (a b : Body), a.level < k → a.stage.m ≤ 2 →
      b.stage.m ≤ 2 → Same a b → Alike a b from
    enough (q.level+1) q r (by omega) qSmall rSmall same
  intro k
  induction k with
  | zero => intro a b lim;omega
  | succ k ih =>
    intro a b le left right equiv
    by_cases stop : a.boundary
    · have done := equiv.closed stop
      exact stamps equiv (stop.1.trans done.1.symm) (stop.2.trans done.2.symm)
    have kind := equiv.kind_eq stop
    have live := equiv.live stop
    have changed := equiv.next stop 0
    have price := prices equiv
    obtain ⟨n,x,u⟩ := a
    obtain ⟨m,y,v⟩ := b
    cases n <;> cases m
    case succ.zero | zero.succ => simp [Body.kind] at kind
    case succ.succ n m =>
      simp only [Body.level] at le
      have eq := ih _ _ (by simp [Body.next,Body.level];omega :
          ((Body.mk (n+1) x u).next 0).level < k)
        (by simpa [Body.next] using left) (by simpa [Body.next] using right) changed
      simp only [Alike,Body.next,Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one,advances] at eq
      exact ⟨congrArg Nat.succ eq.1,eq.2⟩
    case zero.zero =>
      cases x <;> cases y <;> simp [Body.kind,Phase.level] at kind
      case strings.strings =>
        simp [Body.boundary] at stop live
        simp only [Phase.m] at left right
        simp only [Body.minimum,Phase.minimum] at price
        apply stamps equiv rfl
        dsimp only;congr 1
        split at price <;> split at price <;> omega
      case low.low =>
        simp only [Body.level,Phase.level] at le
        have eq := ih _ _ (by simp [Body.next,Body.level,Phase.next,Phase.level];omega)
          (by simpa [Body.next,Phase.next,Phase.m] using left)
          (by simpa [Body.next,Phase.next,Phase.m] using right) changed
        simpa [Alike,Body.next,Phase.next,advances] using eq
      case high.high m a n b =>
        have bound := a.toNat_lt
        simp only [Body.level,Phase.level] at le
        have eq := ih _ _ (by simp [Body.next,Body.level,Phase.next,Phase.level,size];omega)
          (by simpa [Body.next,Phase.next,Phase.m] using left)
          (by simpa [Body.next,Phase.next,Phase.m] using right) changed
        simp [Alike,Body.next,Phase.next,advances,size] at eq
        have ab : a = b := by simpa using congrArg UInt8.ofNat eq.1
        simp [Alike,eq.2.1,eq.2.2,ab]

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language

def wordSide : Body := ⟨0,.strings 2,none⟩
def rawSide : Body := ⟨2,.strings 0,none⟩

theorem trap : wordSide.minimum = rawSide.minimum ∧ ¬ Same wordSide rawSide := by
  refine ⟨rfl,?_⟩
  intro eq
  have hit := eq.kind_eq (by simp [wordSide,Body.boundary])
  exact (by decide : wordSide.kind ≠ rawSide.kind) hit

def stages (c : Stamp) (m : Nat) :=
  let ordinary := [0,1,2,3,6,7,31,255].map fun n => Body.mk n (.strings m) c
  let waiting := (List.range 7).map fun n => Body.mk n (.low m) c
  let partly := (List.range 256).map fun k => Body.mk 0 (.high m (UInt8.ofNat k)) c
  ordinary ++ waiting ++ partly

end RCompress.Gzip.Resume.Language
