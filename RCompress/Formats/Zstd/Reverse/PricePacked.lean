import RCompress.Formats.Zstd.Reverse.PricePattern
import RCompress.Formats.Zstd.Reverse.DeferredPack

namespace RCompress.Zstd.Backward.Deferred.Reduce

def flags (a b c : Bool) := flag a+2*flag b+4*flag c

theorem bits (a b c : Bool) :
    let n := flags a b c
    n < 8 ∧ decide (n%2 = 1) = a ∧ decide (n/2%2 = 1) = b ∧ decide (n/4%2 = 1) = c := by
  cases a <;> cases b <;> cases c <;> decide +kernel

def pack (d : Nat) (s : Form) :=
  digit d s.a (digit d s.b (digit d s.c (flags s.x s.y s.terminal)))

def unpack (d i : Nat) : Form :=
  let n := removeDigit d i
  let m := removeDigit d n
  let t := removeDigit d m
  ⟨takeDigit d i, takeDigit d n, takeDigit d m,
    decide (t%2 = 1),decide (t/2%2 = 1),decide (t/4%2 = 1)⟩

def space (d : Nat) := (d+1)*((d+1)*((d+1)*8))
def address (d : Nat) (s : Pattern) := pack d (project s)
def read (d n : Nat) := (unpack d n).restore

variable {s : Form} {p : Pattern} {d : Nat}

theorem field (fit : s.Fits d) : unpack d (pack d s) = s ∧ pack d s < space d := by
  have ⟨one,two,three⟩ := fit
  have ⟨lo,x,y,t⟩ := bits s.x s.y s.terminal
  refine ⟨?_,digit_range one (digit_range two (digit_range three lo))⟩
  simp only [unpack,pack,(get one _).1,(get one _).2,(get two _).1,(get two _).2,
    (get three _).1,(get three _).2,x,y,t]

theorem exact (h : d ≤ 131071) (can : Canonical p) (fit : p.Fits d) :
    read d (address d p) = p ∧ address d p < 2^54 := by
  have d1 := Nat.succ_le_succ h
  have width : space d ≤ space 131071 :=
    Nat.mul_le_mul d1 (Nat.mul_le_mul d1 (Nat.mul_le_mul_right _ d1))
  have ⟨one,two⟩ := field (room fit)
  exact ⟨by rw [read,address,one,restore can fit],Nat.lt_of_lt_of_le two width⟩

def record (d : Nat) (s : Pattern) := (address d (reduce s).1,(reduce s).2)

theorem observes (small : d ≤ 131071) (ok : p.Valid) (fit : p.Fits d)
    (r : Repeats) (l : Nat) :
    let z := record d p
    z.1 < 2^54 ∧ z.2+due (read d z.1).book r l = due p.book r l := by
  have ⟨round,hi⟩ := exact small (canonical p) (within ok fit)
  exact ⟨hi,by simp only [record,round];exact (reduced ok).amount ..⟩

end RCompress.Zstd.Backward.Deferred.Reduce
