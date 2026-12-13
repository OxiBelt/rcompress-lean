import RCompress.Experiments.PeakTables

namespace RCompress.Brotli.Limit.Peak
open Wire Run Run.Aux

def state := Categories.mk largeCategory largeCategory largeCategory
def modes := List.replicate 256 0
def litCode := treeOf (pair 256 0)
def cmdCode := treeOf (pair 704 136)

def tables (flag : Design) : Coding :=
  ⟨params flag,modes.toArray,(positions 16384).toArray,(positions 1024).toArray,
   (List.replicate 256 litCode).toArray,(List.replicate 256 cmdCode).toArray,
   (List.replicate 256 (distanceCode flag)).toArray⟩

def headerBits (flag : Design) :=
  catBits ++ (catBits ++ (catBits ++ (low 2 3 ++ (low 4 15 ++ (putFields 2 modes ++
    (putSmallCount 256 ++ (mapWire 16384 ++ (putSmallCount 256 ++
      (mapWire 1024 ++ lastBooks flag)))))))))

theorem headerSize (flag : Design) : (headerBits flag).length = budget flag.used := by
  have len : (putSmallCount 256).length = 11 := by decide +kernel
  simp only [headerBits,List.length_append,low_length,putFields_len,catSize,
    show modes.length = 256 from List.length_replicate,len,costMap (by decide : 256 ≤ 16384),
    costMap (by decide : 256 ≤ 1024),lastSize,budget]
  omega

def booksOnly (flag : Design) : Grammar (Categories × Coding) := do
  let lit ← Grammar.many (prefixCode 256) 256
  let commands ← Grammar.many (prefixCode 704) 256
  let dist ← Grammar.many (prefixCode (params flag).alphabet) 256
  if dist.all (distanceBookOK (params flag)) then
    return (state,⟨params flag,modes.toArray,(positions 16384).toArray,(positions 1024).toArray,
      lit.toArray,commands.toArray,dist.toArray⟩)
  else Grammar.reject

theorem join {α β : Type} {g : Grammar α} {f : α → Grammar β}
    {l r tail : Bits} {x : α} {y : β}
    (head : ∀ u, g.run (l ++ u) = some (x,u)) (endAt : (f x).run r = some (y,tail)) :
    (g >>= f).run (l ++ r) = some (y,tail) := by
  rw [Grammar.run_bind,head,Option.bind_some];exact endAt

theorem readLast (flag : Design) (r : Bits) :
    (booksOnly flag).run (lastBooks flag ++ r) = some ((state,tables flag),r) := by
  have permitted : (List.replicate 256 (distanceCode flag)).all (distanceBookOK (params flag)) := by
    apply List.all_eq_true.mpr
    intro t mem
    rw [List.eq_of_mem_replicate mem]
    exact validDistance _
  have tags := input (extent flag).2.2 (extent flag).2.1
  rw [lastBooks,List.append_assoc,List.append_assoc,booksOnly]
  refine join (many (paired (by decide : 0+1 < 256)) 256) ?_
  refine join (many (paired (by decide : 136+1 < 704)) 256) ?_
  refine join (many tags 256) ?_
  unfold distanceCode at permitted
  rw [ite_eq_left permitted]
  unfold tables litCode cmdCode distanceCode;rfl

theorem modesRead (r : Bits) :
    (Grammar.fields 2 256).run (putFields 2 modes ++ r) = some (modes,r) :=
  readFields_iff.mpr ⟨List.length_replicate,by intro i mem;rw [List.eq_of_mem_replicate mem];decide,rfl⟩

theorem acceptedHeader (flag : Design) (r : Bits) :
    (coding flag.large).run (headerBits flag ++ r) = some ((state,tables flag),r) := by
  have post (r : Bits) : (Grammar.field 2).run (low 2 3 ++ r) = some (3,r) :=
    readLow_emit (by decide : 3 < 2^2) _
  have direct (r : Bits) : (Grammar.field 4).run (low 4 15 ++ r) = some (15,r) :=
    readLow_emit (by decide : 15 < 2^4) _
  simp only [headerBits,List.append_assoc]
  rw [coding]
  refine join catRead ?_
  refine join catRead ?_
  refine join catRead ?_
  refine join post ?_
  refine join direct ?_
  refine join modesRead ?_
  refine join (small_emit (by decide : 1 ≤ 256) (by decide)) ?_
  refine join (map_read (by decide : 256 ≤ 16384)) ?_
  refine join (small_emit (by decide : 1 ≤ 256) (by decide)) ?_
  refine join (map_read (by decide : 256 ≤ 1024)) ?_
  simp only [show largeCategory.size = 256 from rfl,show 64*256 = 16384 from rfl,
    show 4*256 = 1024 from rfl,show 15*2^3 = 120 from rfl,
    ← show params flag = Distances.mk 3 120 flag.large from rfl,
    ← show state = Categories.mk largeCategory largeCategory largeCategory from rfl]
  exact readLast flag r

theorem describesHeader (flag : Design) :
    (coding flag.large).accepts (state,tables flag) (headerBits flag) := by
  apply accept_of_run
  simpa using acceptedHeader flag []

theorem largest (flag : Bool) :
    (coding flag).accepts (state,tables (widest flag)) (headerBits (widest flag)) ∧
    ∀ c bs, (coding flag).accepts c bs → bs.length ≤ (headerBits (widest flag)).length := by
  refine ⟨describesHeader (widest flag),?_⟩
  rintro ⟨cats,books⟩ bs h
  have le := (Limit.read (Grammar.run_append _ h [])).1
  rw [headerSize]
  simpa [widest,ceiling] using le

end RCompress.Brotli.Limit.Peak
