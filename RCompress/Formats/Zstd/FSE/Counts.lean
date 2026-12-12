import RCompress.Formats.Zstd.FSE.Bounded
import RCompress.Formats.Zstd.FSE.Build

namespace RCompress.Zstd.FSE
open Wire

/-- Number of additional zero frequencies after a zero entry. -/
inductive ZeroRun : Nat → Bits → Prop where
  | last {n b} : n < 3 → Field 2 n b → ZeroRun n b
  | next {n a b} : Field 2 3 a → ZeroRun n b → ZeroRun (3+n) (a ++ b)

def zeros (n : Nat) : Bits :=
  if n < 3 then low 2 n else low 2 3 ++ zeros (n-3)
termination_by n
decreasing_by omega

theorem zeros_spec (n : Nat) : ZeroRun n (zeros n) := by
  rw [zeros]
  split
  next short => exact .last short (field_iff.mpr ⟨by omega,rfl⟩)
  next long =>
    have h := ZeroRun.next (field_iff.mpr ⟨by decide,rfl⟩) (zeros_spec (n-3))
    rwa [Nat.add_sub_of_le (Nat.le_of_not_lt long)] at h
termination_by n
decreasing_by omega

def getZeros : Nat → Reader Nat
  | 0, _ => none
  | fuel+1, bs => do
    let (n, rest) ← readLow 2 bs
    if n < 3 then some (n,rest) else
      let (k, tail) ← getZeros fuel rest
      return (3+k,tail)

variable {fuel n : Nat} {bs rest : Bits}

theorem zeros_sound (run : getZeros fuel bs = some (n,rest)) :
    ∃ front, ZeroRun n front ∧ bs = front ++ rest := by
  induction fuel generalizing bs n with
  | zero => contradiction
  | succ fuel ih =>
    rw [getZeros] at run
    obtain ⟨⟨x,r⟩,head,tail⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨fit,rfl⟩ := readLow_iff.mp head
    dsimp only at tail
    split at tail
    next short => cases tail; exact ⟨_,.last short (field_iff.mpr ⟨fit,rfl⟩),rfl⟩
    next long =>
      have eq : x = 3 := by omega
      subst x
      obtain ⟨⟨k,u⟩,result,done⟩ := Option.bind_eq_some_iff.mp tail
      cases done
      obtain ⟨_,z,rfl⟩ := ih result
      exact ⟨_,.next (field_iff.mpr ⟨fit,rfl⟩) z, (List.append_assoc ..).symm⟩

theorem ZeroRun.read (ok : ZeroRun n bs) (enough : n < fuel) (rest : Bits) :
    getZeros fuel (bs ++ rest) = some (n,rest) := by
  induction ok generalizing fuel with
  | last lt field =>
    obtain ⟨fit,rfl⟩ := field_iff.mp field
    cases fuel with
    | zero => omega
    | succ k => simp [getZeros,readLow_emit fit,lt]
  | next field _ ih =>
    obtain ⟨fit,rfl⟩ := field_iff.mp field
    cases fuel with
    | zero => omega
    | succ k => simp [getZeros,readLow_emit fit,ih (fuel := k) (by omega)]

def frequency (x : Nat) : Int := Int.ofNat x - 1

theorem frequency_bound (n x : Nat) (pos : 0 < n) (v : x ≤ n+1) (nonzero : x ≠ 1) :
    0 < (frequency x).natAbs ∧ (frequency x).natAbs ≤ n := by
  cases x with
  | zero => exact ⟨by decide,pos⟩
  | succ x =>
    have e : frequency (x+1) = (x : Int) := by simp [frequency]
    rw [e, Int.natAbs_natCast]
    omega

/-- Remaining normalized mass determines the next numeric alphabet.
    Zero runs can only occur before completion. -/
inductive Counts : Nat → Distribution → Bits → Prop where
  | done : Counts 0 [] []
  | nonzero {n x a b ps} : 0 < n → x ≠ 1 → BoundedField (n+1) x a →
    Counts (n-(frequency x).natAbs) ps b →
    Counts n (frequency x :: ps) (a ++ b)
  | skip {n extra a b c ps} : 0 < n → BoundedField (n+1) 1 a → ZeroRun extra b →
    Counts n ps c → Counts n (List.replicate (extra+1) 0 ++ ps) (a ++ b ++ c)

def getCounts : Nat → Nat → Reader Distribution
  | 0, n, bs => if n = 0 then some ([],bs) else none
  | fuel+1, n, bs => do
    if n = 0 then some ([],bs) else
      let (x, rest) ← getBound (n+1) bs
      if x = 1 then
        let (z, tail) ← getZeros (fuel+1) rest
        if z ≤ fuel then
          let (ps, finalBits) ← getCounts fuel n tail
          if z + ps.length ≤ fuel then
            some (List.replicate (z+1) 0 ++ ps, finalBits)
          else none
        else none
      else
        let p := frequency x
        let (ps, finalBits) ← getCounts fuel (n-p.natAbs) rest
        return (p :: ps, finalBits)

variable {ps : Distribution}

theorem Counts.mass (ok : Counts n ps bs) : (ps.map Int.natAbs).sum = n := by
  induction ok with
  | done => rfl
  | nonzero pos ne bound _ ih =>
    have le := frequency_bound _ _ pos bound.1 ne
    simp only [List.map_cons,List.sum_cons,ih]
    omega
  | skip _ _ _ _ ih =>
    simp [ih]

theorem counts_sound (run : getCounts fuel n bs = some (ps, rest)) :
    ps.length ≤ fuel ∧ ∃ front, Counts n ps front ∧ bs = front ++ rest := by
  induction fuel generalizing bs ps n with
  | zero =>
    rw [getCounts] at run
    split at run
    next e => subst n; cases run; exact ⟨by simp,_,.done,rfl⟩
    next => contradiction
  | succ fuel ih =>
    rw [getCounts] at run
    split at run
    next e => subst n; cases run; exact ⟨by simp,_,.done,rfl⟩
    next ne =>
      have pos : 0 < n := by omega
      obtain ⟨⟨x,r⟩,read,action⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨_,field,rfl⟩ := getBound_exact (Nat.zero_lt_succ _) _ _ _ |>.mp read
      dsimp only at action
      split at action
      next eq =>
        subst x
        obtain ⟨⟨z,t⟩,zr,more⟩ := Option.bind_eq_some_iff.mp action
        obtain ⟨_,zeros,rfl⟩ := zeros_sound zr
        dsimp only at more
        split at more
        next fits =>
          obtain ⟨⟨qs,u⟩,sub,finish⟩ := Option.bind_eq_some_iff.mp more
          dsimp only at finish
          split at finish
          next le =>
            cases finish
            obtain ⟨_,_,path,rfl⟩ := ih sub
            exact ⟨by rw [List.length_append,List.length_replicate]; omega,
              _,.skip pos field zeros path,by simp⟩
          next => contradiction
        next => contradiction
      next nz =>
        obtain ⟨⟨qs,u⟩,sub,finish⟩ := Option.bind_eq_some_iff.mp action
        cases finish
        obtain ⟨le,_,path,rfl⟩ := ih sub
        exact ⟨Nat.succ_le_succ le,_,.nonzero pos nz field path,(List.append_assoc ..).symm⟩

theorem Counts.read (ok : Counts n ps bs) (enough : ps.length ≤ fuel) (rest : Bits) :
    getCounts fuel n (bs ++ rest) = some (ps,rest) := by
  induction ok generalizing fuel with
  | done => cases fuel <;> simp [getCounts]
  | @nonzero n x a b ps pos ne bound _ ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have field : getBound (n+1) (a ++ (b ++ rest)) = some (x,b ++ rest) :=
        (getBound_exact (Nat.zero_lt_succ _) ..).mpr ⟨a,bound,rfl⟩
      simp [getCounts, Nat.ne_of_gt pos, field, ne, ih (Nat.le_of_succ_le_succ enough)]
  | @skip n extra a b c ps pos bound z _ ih =>
    simp only [List.length_append,List.length_replicate] at enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      have field : getBound (n+1) (a ++ (b ++ (c ++ rest))) = some (1,b ++ (c ++ rest)) :=
        (getBound_exact (Nat.zero_lt_succ _) ..).mpr ⟨a,bound,rfl⟩
      simp [getCounts, Nat.ne_of_gt pos, field, z.read (fuel := fuel+1) (by omega),
        show extra ≤ fuel by omega, ih (fuel := fuel) (by omega),
        show extra + ps.length ≤ fuel by omega]

end RCompress.Zstd.FSE
