import RCompress.Cost.MapLimit

namespace RCompress.Brotli.Limit
open Wire

def maximum (large : Bool) := if large then 1056 else 520
def budget (cap : Nat) :=
  3*categoryBits + 6 + 512 + 2*11 + mapBits 16384 + mapBits 1024 +
  256*allowance 256 + 256*allowance 704 + 256*allowance cap

def ceiling (large : Bool) := budget (maximum large)

theorem values : ceiling false = 2219074 ∧ ceiling true = 2905154 := by decide +kernel

theorem parameters {p x : Nat} (post : p < 4) (direct : x < 16) (large : Bool) :
    let a := Distances.mk p (x*2^p) large
    a.Physical ∧ 2 ≤ a.cutoff 63 ∧ a.cutoff 63 ≤ maximum large ∧ a.alphabet ≤ 1128 := by
  have all : ∀ i : Fin 4, ∀ j : Fin 16, ∀ flag : Bool,
      let a := Distances.mk i.val (j.val*2^i.val) flag
      a.postBits ≤ 3 ∧ a.direct ≤ 120 ∧ 2 ≤ a.cutoff 63 ∧
      a.cutoff 63 ≤ maximum flag ∧ a.alphabet ≤ 1128 := by decide +kernel
  obtain ⟨a,b,c,d,e⟩ := all ⟨p,post⟩ ⟨x,direct⟩ large
  exact ⟨⟨a,b⟩,c,d,e⟩

def ShortArray (a : Array Code) := ∀ c ∈ a, Short c 15

structure Table (c : Coding) : Prop where
  physical : c.params.Physical
  literals : ShortArray c.literals
  commands : ShortArray c.commands
  distances : ShortArray c.distances
  active : ∀ tree ∈ c.distances, tree.Limited (c.params.cutoff 63)

structure Caps (s : Categories) : Prop where
  literals : BoundedCat s.literals
  commands : BoundedCat s.commands
  distances : BoundedCat s.distances

variable {bs r : Bits} {n k t : Nat} {cs : List Code} {a : Distances} {flag : Bool}
  {c : Coding} {s : Categories}

theorem books (small : n ≤ 2048) (part : k ≤ n) (pos : 0 < k)
    (got : (Grammar.many (prefixCode n) t).run bs = some (cs,r))
    (legal : ∀ z ∈ cs, z.Limited n → z.Limited k) :
    bs.length ≤ t*allowance k+r.length ∧ ShortArray cs.toArray ∧ ∀ z ∈ cs, z.Limited k := by
  induction t generalizing bs cs with
  | zero => cases got;simp [ShortArray]
  | succ t ih =>
    simp only [Grammar.many,Grammar.run_bind] at got
    obtain ⟨⟨tree,_⟩,read,more⟩ := Option.bind_eq_some_iff.mp got
    dsimp only at more
    obtain ⟨⟨xs,_⟩,rest,endAt⟩ := Option.bind_eq_some_iff.mp more
    dsimp only at endAt
    cases endAt
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp legal
    have narrow := head (prefix_limited read)
    have size := bounded small part pos read narrow
    have width := (unrestricted small (by omega) read).2
    obtain ⟨len,later,active⟩ := ih rest tail
    refine ⟨by rw [Nat.succ_mul];omega,?_,List.forall_mem_cons.mpr ⟨narrow,active⟩⟩
    simpa [ShortArray] using (And.intro width later : Short tree 15 ∧ ShortArray xs.toArray)

theorem withCap (got : (coding flag).run bs = some ((s,c),r)) :
    bs.length ≤ ceiling flag+r.length ∧ Caps s ∧ Table c ∧
    ∀ m, 0 < m → (∀ tree ∈ c.distances, tree.Limited m) →
      bs.length ≤ budget m+r.length := by
  simp only [coding,Grammar.run_bind] at got
  obtain ⟨⟨l,a⟩,lit,one⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨⟨i,b⟩,tag,two⟩ := Option.bind_eq_some_iff.mp one
  obtain ⟨⟨d,y⟩,dist,three⟩ := Option.bind_eq_some_iff.mp two
  obtain ⟨⟨p,z⟩,post,four⟩ := Option.bind_eq_some_iff.mp three
  obtain ⟨⟨x,f⟩,direct,five⟩ := Option.bind_eq_some_iff.mp four
  obtain ⟨⟨modes,g⟩,array,six⟩ := Option.bind_eq_some_iff.mp five
  obtain ⟨⟨nl,h⟩,nlTag,seven⟩ := Option.bind_eq_some_iff.mp six
  obtain ⟨⟨lm,j⟩,litMap,eight⟩ := Option.bind_eq_some_iff.mp seven
  obtain ⟨⟨nd,v⟩,ndTag,nine⟩ := Option.bind_eq_some_iff.mp eight
  obtain ⟨⟨dm,o⟩,distMap,ten⟩ := Option.bind_eq_some_iff.mp nine
  obtain ⟨⟨ls,u⟩,literalTrees,eleven⟩ := Option.bind_eq_some_iff.mp ten
  obtain ⟨⟨is,w⟩,cmdTrees,twelve⟩ := Option.bind_eq_some_iff.mp eleven
  obtain ⟨⟨ds,tail⟩,distTrees,last⟩ := Option.bind_eq_some_iff.mp twelve
  dsimp only at last
  split at last
  next legal =>
    cases last
    obtain ⟨lCost,litBound⟩ := categoryRead lit
    obtain ⟨iCost,cmdBound⟩ := categoryRead tag
    obtain ⟨dCost,distBound⟩ := categoryRead dist
    obtain ⟨postSmall,pCost⟩ := field post
    obtain ⟨directSmall,xCost⟩ := field direct
    obtain ⟨valid,lo,hi,upper⟩ := parameters postSmall directSmall flag
    have modeCost : f.length = l.size*2+g.length := by
      obtain ⟨len,_,eq⟩ := readFields_iff.mp array
      change f = _ at eq
      rw [eq,List.length_append,putFields_len,len]
    have count1 := few nlTag
    have count2 := few ndTag
    have ll := small_bounds nlTag
    have dl := small_bounds ndTag
    have lmCost := mapRead ll.1 ll.2 litMap
    have dmCost := mapRead dl.1 dl.2 distMap
    obtain ⟨litCost,litOk,_⟩ := books (by decide) (Nat.le_refl 256) (by decide)
      literalTrees (fun _ _ h => h)
    obtain ⟨commandCost,cmdOk,_⟩ := books (by decide) (Nat.le_refl 704) (by decide)
      cmdTrees (fun _ _ h => h)
    let params := Distances.mk p (x*2^p) flag
    have reduced (tree : Code) (mem : tree ∈ ds) (cap : tree.Limited params.alphabet) :
        tree.Limited (params.cutoff 63) := fun _ on =>
      (Distances.allowed_cut valid).mp (distanceBook_sound cap (List.all_eq_true.mp legal tree mem) on)
    obtain ⟨_,distOk,live⟩ := books (by exact Nat.le_trans upper (by decide) : params.alphabet ≤ 2048)
      (params.in_alphabet 63) (Nat.lt_of_lt_of_le (by decide : 0 < 2) lo) distTrees reduced
    have estimate (m : Nat) (pos : 0 < m) (small : ∀ tree ∈ ds, tree.Limited m) :
        bs.length ≤ budget m+r.length := by
      have support (tree : Code) (inside : tree ∈ ds) (lim : tree.Limited params.alphabet) :
          tree.Limited (min params.alphabet m) :=
        fun z on => Nat.lt_min.mpr ⟨lim _ on,small tree inside _ on⟩
      have le : 0 < params.alphabet := Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (by decide : 0 < 2) lo) (params.in_alphabet 63)
      have range := (books (n := params.alphabet) (Nat.le_trans upper (by decide))
        (Nat.min_le_left _ m) (Nat.lt_min.mpr ⟨le,pos⟩) distTrees support).1
      have cap : nd*allowance (min params.alphabet m) ≤ 256*allowance m :=
        Nat.mul_le_mul dl.2 (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.min_le_right ..)) _)
      have lMax := litBound.2.1
      have iMax := cmdBound.2.1
      have dMax := distBound.2.1
      simp only [budget,mapBits,allowance,categoryBits,params] at *
      omega
    refine ⟨?_,⟨litBound,cmdBound,distBound⟩,
      ⟨valid,litOk,cmdOk,distOk,by simpa using live⟩,?_⟩
    · apply estimate (maximum flag) (by cases flag <;> decide)
      exact fun tree inside _ on => Nat.lt_of_lt_of_le (live _ inside _ on) hi
    · intro m positive active
      exact estimate m positive (by simpa using active)
  next => contradiction

theorem read (got : (coding flag).run bs = some ((s,c),r)) :
    bs.length ≤ ceiling flag+r.length ∧ Caps s ∧ Table c :=
  ⟨(withCap got).1,(withCap got).2.1,(withCap got).2.2.1⟩

end RCompress.Brotli.Limit
