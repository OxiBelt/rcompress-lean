import RCompress.Formats.Deflate.DLocateModel

namespace RCompress.Deflate.Describe.Pulse.Flank

theorem fixed_span (u : Nat) (xs ys : List Nat) (w : Nat)
    (diff : (u::xs).getLast? ≠ some w) :
    span u (xs ++ w::ys) = span u xs := by
  induction xs with
  | nil =>
    have ne : u ≠ w := by simpa using diff
    simp [span,ne]
  | cons v xs ih =>
    rw [List.cons_append,span,span]
    split
    next eq =>
      subst v
      rw [ih (by simpa [List.getLast?_cons] using diff)]
    next => rfl

theorem before (xs : List Nat) (w : Nat) (ys : List Nat) (diff : xs.getLast? ≠ some w) :
    batches (xs ++ w::ys) = batches xs ++ batches (w::ys) := by
  cases xs with
  | nil => simp [batches]
  | cons u us =>
    have stop : (us.drop (span u us)).getLast? ≠ some w := by
      rw [List.getLast?_drop]
      split
      · simp
      next less =>
        cases us with
        | nil => simp at less
        | cons v vs => simpa [List.getLast?_cons] using diff
    have spanLe : span u us ≤ us.length := by
      have h := congrArg List.length (after u us).1
      simp only [List.length_append,List.length_replicate] at h
      omega
    rw [List.cons_append,batches,batches,fixed_span u us ys _ diff,
      List.drop_append_of_le_length spanLe,before _ w ys stop,List.cons_append]
termination_by xs.length
decreasing_by subst_vars;simp;omega

theorem batch {w : Nat} {xs : List Nat} (n : Nat) (change : xs.head? ≠ some w) :
    batches (List.replicate (n+1) w ++ xs) = ⟨w,n⟩::batches xs := by
  rw [List.replicate_succ,List.cons_append,batches,span_replicate,span_stop change,
    Nat.add_zero,List.drop_left' (by simp)]

end RCompress.Deflate.Describe.Pulse.Flank

namespace RCompress.Deflate.Describe.Pulse.Flank

def edit (w v a b : Nat) : List Batch := [⟨w,a⟩,⟨v,0⟩,⟨w,b⟩]

theorem change (a b w v : Nat) (xs ys : List Nat) :
    (xs ++ List.replicate (a+b+3) w ++ ys).set (xs.length + (a+1)) v =
    xs ++ (List.replicate (a+1) w ++ v :: (List.replicate (b+1) w ++ ys)) := by
  have cut : List.replicate (a+b+3) w =
      List.replicate (a+1) w ++ w :: List.replicate (b+1) w := by
    rw [← List.replicate_succ, List.replicate_append_replicate,
      show a+b+3 = a+1+(b+1+1) by omega]
  rw [cut,List.append_assoc xs,List.set_append_right _ _ (by omega),
    Nat.add_sub_cancel_left,List.append_assoc,List.set_append_right _ _ (by simp),
    List.length_replicate,Nat.sub_self,List.cons_append]
  rfl

theorem split (a b w v : Nat) (xs ys : List Nat)
    (left : xs.getLast? ≠ some w) (right : ys.head? ≠ some w) (distinct : w ≠ v) :
    batches ((xs ++ List.replicate (a+b+3) w ++ ys).set (xs.length+(a+1)) v) =
      batches xs ++ edit w v a b ++ batches ys := by
  rw [change,List.replicate_succ,List.cons_append,before _ _ _ left,
    ← List.cons_append,← List.replicate_succ,batch a (by simpa using Ne.symm distinct)]
  have stop : (List.replicate (b+1) w ++ ys).head? ≠ some v := by
    rw [List.replicate_succ,List.cons_append,List.head?_cons]
    simpa using distinct
  have singleton := batch 0 stop
  change batches (v::(List.replicate (b+1) w ++ ys)) = _ at singleton
  rw [singleton,batch b right,List.append_assoc]
  rfl

end RCompress.Deflate.Describe.Pulse.Flank

namespace RCompress.Deflate.Describe.Pulse.Flank
open Joint

def Agree (a b : List Batch) :=
  group a 0 = group b 0 ∧ ∀ w, stats a w = stats b w

theorem localized {a b c d w v : Nat} (pos : 0 < w) (diff : w ≠ v)
    (eq : shape a b = shape c d) : Agree (edit w v a b) (edit w v c d) := by
  have untouched (s : Nat) (h : s ≠ w) :
      group (edit w v a b) s = group (edit w v c d) s := by
    simp [group,edit,List.filter_cons,Ne.symm h]
  refine ⟨untouched 0 (by omega),?_⟩
  intro s
  by_cases hit : s = w
  · subst s
    have extract (r t : Nat) : group (edit w v r t) w = pieces w r t := by
      simp [group,edit,pieces,Ne.symm diff]
    rw [stats,stats,extract,extract,collect_pair,collect_pair,eq]
  · rw [stats,stats,untouched _ hit]

theorem expand {a b : List Batch} (eq : Agree a b) (xs ys : List Batch) :
    Agree (xs++a++ys) (xs++b++ys) := by
  have app (us vs : List Batch) (w : Nat) : group (us++vs) w = group us w ++ group vs w :=
    List.filter_append ..
  constructor
  · rw [app,app,app,app,eq.1]
  · intro w
    have localEq := eq.2 w
    unfold stats at *
    simp only [app,Box.append,localEq]

theorem equal {a b c d w v : Nat} {xs ys : List Nat}
    (pos : 0 < w) (diff : w ≠ v)
    (left : xs.getLast? ≠ some w) (right : ys.head? ≠ some w)
    (eq : shape a b = shape c d) :
    Agree (batches ((xs ++ List.replicate (a+b+3) w ++ ys).set (xs.length+(a+1)) v))
      (batches ((xs ++ List.replicate (c+d+3) w ++ ys).set (xs.length+(c+1)) v)) := by
  rw [split _ _ _ _ _ _ left right diff,split _ _ _ _ _ _ left right diff]
  exact expand (localized pos diff eq) _ _

end RCompress.Deflate.Describe.Pulse.Flank

namespace RCompress.Deflate.Describe.Pulse.Flank

def enlarge (s : Site) (n : Nat) (tail : List Nat) : Site :=
  if s.start+s.more+1 = n then {s with more := s.more + span s.width tail} else s

theorem extend {s : Site} {xs l r : List Nat} {i : Nat} (ok : Slice xs 0 i s l r)
    (tail : List Nat) : ∃ z, Slice (xs++tail) 0 i (enlarge s xs.length tail) l z := by
  obtain ⟨eq,start,place,ok,prev,next⟩ := ok
  have n : xs.length = l.length+(s.more+1)+r.length := by
    rw [eq,List.length_append,List.length_append,List.length_replicate]
  cases r with
  | nil =>
    rw [List.length_nil] at n
    rw [enlarge,ite_eq_left (by omega)]
    obtain ⟨extra,stop⟩ := after s.width tail
    refine ⟨_,?_,start,place,Nat.le_trans ok (Nat.le_add_right ..),prev,stop⟩
    dsimp only
    rw [eq,List.append_nil,show s.more+span s.width tail+1 = s.more+1+span s.width tail by omega,
      ← List.replicate_append_replicate (n := s.more+1) (m := span s.width tail)]
    simp only [List.append_assoc]
    exact congrArg (fun t => l ++ (List.replicate (s.more+1) s.width ++ t)) extra
  | cons h t =>
    rw [List.length_cons] at n
    rw [enlarge,ite_eq_right (by omega)]
    exact ⟨(h::t)++tail,by rw [eq,List.append_assoc],start,place,ok,prev,next⟩

def query (a : Array Site) (tail : List Nat) (i : Nat) :=
  a[i]?.map (fun s => enlarge s a.size tail)

theorem lookup {xs suffix : List Nat} {i : Nat} {s : Site}
    (hit : query (table xs) suffix i = some s) :
    let t := xs ++ suffix
    Slice t 0 i s (t.take s.start) (t.drop (s.start+s.more+1)) := by
  obtain ⟨u,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨z,ok⟩ := extend (recover found) suffix
  rw [space]
  exact canonical ok

end RCompress.Deflate.Describe.Pulse.Flank

namespace RCompress.Deflate.Describe.Pulse.Flank

inductive Key where
  | edge (i : Nat)
  | middle (start width more : Nat) (v : Bank)
  deriving Repr, DecidableEq, BEq

def mark (i v : Nat) : Option Site → Key
  | none => .edge i
  | some s =>
    if 0 < s.width ∧ s.width ≠ v ∧ 0 < s.offset ∧ s.offset < s.more then
      .middle s.start s.width s.more (shape (s.offset-1) (s.more-s.offset-1))
    else .edge i

def key (a : Array Site) (tail : List Nat) (i v : Nat) := mark i v (query a tail i)

theorem middle {i v start w n : Nat} {bin : Bank} {xs tail : List Nat}
    (eq : key (table xs) tail i v = Key.middle start w n bin) :
    let both := xs++tail
    let l := both.take start
    let r := both.drop (start+n+1)
    ∃ a b, 0 < w ∧ w ≠ v ∧ bin = shape a b ∧ i = l.length+(a+1) ∧
      both = l ++ List.replicate (a+b+3) w ++ r ∧
      l.getLast? ≠ some w ∧ r.head? ≠ some w := by
  rw [key,mark.eq_def] at eq
  split at eq
  · contradiction
  next s h =>
    split at eq
    next ok =>
      obtain ⟨pos,diff,left,right⟩ := ok
      cases eq
      obtain ⟨data,_,inside,_,first,last⟩ := lookup h
      refine ⟨s.offset-1,s.more-s.offset-1,pos,diff,rfl,?_,?_,first,last⟩
      · simpa [Nat.sub_add_cancel left] using inside
      · rwa [show s.offset-1 + (s.more-s.offset-1) + 3 = s.more+1 by omega]
    next => contradiction

theorem edge {i j v : Nat} {a : Array Site} {tail : List Nat}
    (eq : key a tail i v = Key.edge j) : i = j := by
  unfold key at eq
  rw [mark.eq_def] at eq
  split at eq
  · exact Key.edge.inj eq
  · split at eq
    · contradiction
    · exact Key.edge.inj eq

end RCompress.Deflate.Describe.Pulse.Flank

namespace RCompress.Deflate.Describe.Pulse.Flank
open Joint

theorem same {xs tail : List Nat} {i j v : Nat}
    (eq : key (table xs) tail i v = key (table xs) tail j v) :
    Agree (batches ((xs++tail).set i v)) (batches ((xs++tail).set j v)) := by
  cases hit : key (table xs) tail j v with
  | edge u =>
    have id := (edge (eq.trans hit)).trans (edge hit).symm
    rw [id]
    exact ⟨rfl,fun _ => rfl⟩
  | middle start w n bin =>
    let both := xs++tail
    let l := both.take start
    let r := both.drop (start+n+1)
    obtain ⟨a,b,pos,diff,first,loc,body,left,right⟩ := middle (eq.trans hit)
    obtain ⟨c,d,_,_,last,loc',body',_,_⟩ := middle hit
    have x : (xs++tail).set i v =
        (l++List.replicate (a+b+3) w++r).set (l.length+(a+1)) v :=
      by rw [show i = l.length+(a+1) from loc];exact congrArg (fun u : List Nat => u.set _ v) body
    have y : (xs++tail).set j v =
        (l++List.replicate (c+d+3) w++r).set (l.length+(c+1)) v :=
      by rw [show j = l.length+(c+1) from loc'];exact congrArg (fun u : List Nat => u.set _ v) body'
    rw [x,y]
    exact equal pos diff left right (first.symm.trans last)

def shortInput := [1,1,1,1,1]

theorem stale :
    key (table shortInput) [] 1 0 = key (table shortInput) [] 3 0 ∧
    key (table shortInput) [1] 1 0 ≠ key (table shortInput) [1] 3 0 ∧
    stats (batches ((shortInput++[1]).set 1 0)) 1 ≠
      stats (batches ((shortInput++[1]).set 3 0)) 1 := by
  decide +kernel

end RCompress.Deflate.Describe.Pulse.Flank
