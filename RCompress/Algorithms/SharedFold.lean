import RCompress.Algorithms.SharedFees

namespace RCompress.Deflate.Cache
open LZ Training PrefixCode

def add (s : Bins) (i : Nat) : Bins :=
  ⟨bump s.counts i,max s.stop (i+1)⟩

def step (s : Tail) (t : Token) : Tail :=
  let d := match offset t with
    | none => s.dd
    | some i => add s.dd i
  ⟨add s.ll (symbol t),d,s.extra+extra t,s.fixed+fixedPrice t⟩

def combine (s : Bins) (events : List Nat) :=
  Bins.mk (events.foldl bump s.counts) (lastUsed s.stop events)

def visit (s : Tail) (ts : List Token) : Tail :=
  ⟨combine s.ll (ts.map symbol),combine s.dd (right ts),
    extras ts+s.extra,Bellman.sum fixedPrice ts+s.fixed⟩

theorem onePass (s : Tail) (ts : List Token) :
    ts.foldl step s = visit s ts := by
  induction ts generalizing s with
  | nil =>
    simp [visit,combine,lastUsed,right,extras,Bellman.sum]
  | cons t ts ih =>
    rw [List.foldl_cons,ih]
    cases t <;>
      simp only [visit,combine,lastUsed,right,step,List.filterMap_cons,List.map_cons,
        offset,add,List.foldl_cons,extras,List.sum_cons,Bellman.sum]
    all_goals congr 1 <;> first | omega | rfl

def begin : Tail := ⟨scan 257 286 [],scan 1 30 [],0,0⟩

def done (s : Tail) : Tail := {s with ll := add s.ll 256}

def cached (ts : List Token) := done (ts.foldl step begin)

theorem cached_eq (ts : List Token) : cached ts = capture ts := by
  simp only [cached,onePass,done,visit,begin,scan,combine,add,capture,left,lastUsed,
    List.foldl_append,List.foldl_cons,List.foldl_nil,Nat.add_zero]

def crop (n : Nat) (s : Bins) := s.counts.toList.take (min n s.stop)

theorem crop_le (n : Nat) (s : Bins) : (crop n s).length ≤ n := by
  rw [crop,List.length_take];omega

def finish (s : Tail) : Input :=
  ⟨crop 286 s.ll,crop 30 s.dd,s.extra,s.fixed,crop_le ..,crop_le ..⟩

theorem finish_eq (s : Tail) (ts : List Token) :
    finish (ts.foldl step s) = extend s ts := by rw [onePass];rfl

end RCompress.Deflate.Cache
