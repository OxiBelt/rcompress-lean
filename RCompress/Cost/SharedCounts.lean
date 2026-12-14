import RCompress.Algorithms.SharedSolo

namespace RCompress.Deflate.Cache
open LZ

/-- Count one token contribution to statistics per transition. -/
def measure (s : Tail) (ts : List Token) (n : Nat) :=
  ts.foldl (fun q t => (fastStep q.1 t,q.2+1)) (s,n)

theorem measured (s : Tail) (ts : List Token) (n : Nat) :
    measure s ts n = (ts.foldl fastStep s,n+ts.length) := by
  induction ts generalizing s n with
  | nil => rfl
  | cons t ts ih =>
    simp only [measure,List.foldl_cons,List.length_cons]
    exact (ih _ _).trans (congrArg (fun m => (_,m)) (show n+1+ts.length = n+(ts.length+1) by omega))

def fullCount (heads : List (List Token)) (tail : List Token) :=
  (heads.map (fun pre => (pre++tail).length)).sum

def sharedCount (heads : List (List Token)) (tail : List Token) :=
  (heads.map List.length).sum+tail.length

theorem total (heads : List (List Token)) (tail : List Token) :
    fullCount heads tail = (heads.map List.length).sum + heads.length*tail.length := by
  induction heads with
  | nil => simp [fullCount]
  | cons a xs ih =>
    unfold fullCount at *
    simp only [List.map_cons,List.sum_cons,List.length_cons,List.length_append,Nat.succ_mul] at ih ⊢
    omega

theorem saved (head : List Token) (others : List (List Token)) (tail : List Token) :
    fullCount (head::others) tail =
      sharedCount (head::others) tail + others.length*tail.length := by
  rw [total,sharedCount,List.length_cons,Nat.succ_mul];omega

theorem storage (s : Tail) (a b : List Token) :
    let candidate := (a++b).foldl fastStep s
    candidate.ll.counts.size + candidate.dd.counts.size = s.ll.counts.size+s.dd.counts.size := by
  simp [fast_eq,onePass,visit,combine]

end RCompress.Deflate.Cache
