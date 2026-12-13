import RCompress.Algorithms.PeriodicSource

namespace RCompress.Brotli.Rolling
open LZ Resume

def localView (t : Tape) (d : Nat) : Snapshot := ⟨t,#[],0,d⟩
def sharedView (t : Tape) (dict : Buffer) (d j : Nat) : Snapshot := ⟨t,dict,j,d-j⟩

variable {t : Tape} {dict : Buffer} {w d j : Nat} {sent h : Bytes}

theorem shared_ok (ok : t.Staged w sent h) (fit : j ≤ dict.size) (enough : d-j ≤ t.available)
    (inside : j ≤ d) (positive : 0 < d) (n : Nat) :
    t.append ((sharedView t dict d j).read 0 n) = cross t dict d j n := by
  let a := sharedView t dict d j
  have size : a.period = d := by simp only [a,sharedView,Snapshot.period];omega
  have valid : a.Valid h := ⟨⟨_,_,ok⟩,fit,enough,by rw [size];exact positive⟩
  have offset : d = min (d-j) h.length+j := by have := ok.available;omega
  rw [valid.scalar,size,crossed ok fit (by omega),fullCopy fit offset]
  rfl

theorem local_ok (ok : t.Staged w sent h) (enough : d ≤ t.available)
    (positive : 0 < d) (n : Nat) :
    t.append ((localView t d).read 0 n) = t.copy d n := by
  have eq : localView t d = sharedView t #[] d 0 := rfl
  rw [eq,shared_ok ok (by simp) enough (by omega) positive]
  simp [cross]

inductive Source where
  | plain (data : Bytes)
  | cycle (a : Snapshot) (n : Nat)
  deriving BEq, Repr

def Source.size : Source → Nat
  | .plain xs => xs.length
  | .cycle _ n => n

def Source.slice (off n : Nat) : Source → Bytes
  | .plain xs => (xs.drop off).take n
  | .cycle a _ => a.read off n

def Source.bytes (s : Source) := s.slice 0 s.size

def generate (e : Environment) (b : Bank) : Effect → Source
  | .inserted => .plain []
  | .word xs => .plain xs
  | .history v => .cycle (localView b.tape v.distance) v.length
  | .shared v j => .cycle (sharedView b.tape e.sources.lz v.distance j) v.length

def update (r : Recent) : Effect → Recent
  | .history v | .shared v _ => r.record v.tag v.distance
  | _ => r

variable {b : Bank} {e : Environment} {prior : History} {effect : Effect}
  {k size : Nat} {op : Instruction}

theorem generated (e : Environment) (b : Bank) (f : Effect) :
    (generate e b f).size = f.length := by cases f <;> rfl

def positive : Effect → Prop
  | .history v | .shared v _ => 0 < v.distance
  | _ => True

theorem nonzero (got : prepare e size k op = some effect) : positive effect := by
  rw [prepare] at got
  split at got
  · cases got;trivial
  · simp only [checkCopy] at got
    split at got
    · contradiction
    split at got
    · split at got
      · split at got <;> cases got <;> simp only [positive] <;> omega
      · contradiction
    · split at got
      · obtain ⟨_,_,sub⟩ := Option.bind_eq_some_iff.mp got
        obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp sub
        split at tail
        · cases tail;trivial
        · contradiction
      · contradiction

theorem Bank.Valid.cycle (ok : b.Valid (capacity e) sent prior)
    (room : access e prior.bytes.size effect) (pos : positive effect) :
    b.commit e effect =
      { b.add (generate e b effect).bytes with recent := update b.recent effect } := by
  cases effect with
  | inserted => simp [Bank.commit,Bank.add,generate,Source.bytes,Source.size,Source.slice,update]
  | word xs => simp [Bank.commit,Bank.add,generate,Source.bytes,Source.size,Source.slice,update]
  | history v =>
    have enough := Nat.le_trans room ok.room
    simp only [Bank.commit,Bank.add,generate,Source.bytes,Source.size,Source.slice,update,
        local_ok ok.1 enough pos]
  | shared v j =>
    have le := ok.room
    simp only [access] at room
    simp only [Bank.commit,Bank.add,generate,Source.bytes,Source.size,Source.slice,update,
      shared_ok (d := v.distance) ok.1 room.2 (by omega) (by omega) pos]

end RCompress.Brotli.Rolling
