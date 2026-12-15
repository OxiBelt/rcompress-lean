import RCompress.Formats.Container.TileBlockQueue

namespace RCompress.Container.Tiles.Blocks.Restart
open Wire

abbrev Plan := List (List Word)

def Legal (c d : Nat) (runs : Plan) := ∀ gs ∈ runs, Chain c d gs

def tags (d : Nat) (runs : Plan) := runs.flatMap fun gs => writeTag d (describe gs)
def body (c : Nat) (runs : Plan) := runs.flatMap (emit (previous c) c)
def wire (c d : Nat) (runs : Plan) := tags d runs ++ body c runs

def readTags (d : Nat) : Nat → Bits → Option (List Tag × Bits)
  | 0,bs => some ([],bs)
  | n+1,bs => do
    let (t,rest) ← readTag d bs
    let (ts,tail) ← readTags d n rest
    return (t::ts,tail)

def readRun (c : Nat) (t : Tag) (bs : Bits) : Option (List Word × Bits) := do
  let (gs,tail) ← Blocks.read (previous c) c t.blocks bs
  if describe gs = t then some (gs,tail) else none

def readBody (c : Nat) : List Tag → Bits → Option (Plan × Bits)
  | [],bs => some ([],bs)
  | t::ts,bs => do
    let (gs,rest) ← readRun c t bs
    let (more,tail) ← readBody c ts rest
    return (gs::more,tail)

def parse (c d n : Nat) (bs : Bits) : Option (Plan × Bits) := do
  let (ts,rest) ← readTags d n bs
  readBody c ts rest

variable {c d n : Nat} {gs : List Word} {t : Tag} {bs tail : Bits}

theorem run_iff :
    readRun c t bs = some (gs,tail) ↔
      Valid (previous c) c gs ∧ describe gs = t ∧ bs = emit (previous c) c gs ++ tail := by
  constructor
  · intro hit
    obtain ⟨⟨rs,rem⟩,got,ok⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨valid,_,eq⟩ := Blocks.exact.mp got
    dsimp only at ok
    split at ok
    next same => cases ok;exact ⟨valid,same,eq⟩
    next => contradiction
  · rintro ⟨valid,rfl,rfl⟩
    rw [readRun]
    change (Blocks.read (previous c) c gs.length _).bind _ = _
    rw [Blocks.inverse valid]
    simp

end RCompress.Container.Tiles.Blocks.Restart

namespace RCompress.Container.Tiles.Blocks.Restart
open Wire

variable {c d n : Nat} {runs : Plan} {bs tail : Bits} {ts : List Tag}

theorem tags_iff :
    readTags d n bs = some (ts,tail) ↔
      ts.length = n ∧ (∀ t ∈ ts, t.Fits d) ∧ bs = ts.flatMap (writeTag d) ++ tail := by
  induction n generalizing bs ts with
  | zero =>
    cases ts <;> simp [readTags]
  | succ n ih =>
    constructor
    · intro hit
      rw [readTags] at hit
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at hit
      obtain ⟨⟨t,more⟩,got,⟨us,r⟩,result,eq⟩ := hit
      cases eq
      obtain ⟨valid,first⟩ := tag_eq.mp got
      obtain ⟨count,legal,last⟩ := ih.mp result
      dsimp only at last
      exact ⟨congrArg Nat.succ count,List.forall_mem_cons.mpr ⟨valid,legal⟩,
        by simp only [first,last,List.flatMap_cons,List.append_assoc]⟩
    · rintro ⟨len,valid,rfl⟩
      cases ts with
      | nil => contradiction
      | cons t ts =>
        obtain ⟨yes,all⟩ := List.forall_mem_cons.mp valid
        rw [readTags,List.flatMap_cons,List.append_assoc]
        have next := ih.mpr ⟨Nat.succ.inj len,all,rfl⟩
        rw [tag_eq.mpr ⟨yes,rfl⟩]
        simp [next]

theorem body_iff :
    readBody c ts bs = some (runs,tail) ↔ (∀ gs ∈ runs, Valid (previous c) c gs) ∧
      runs.map describe = ts ∧ bs = body c runs ++ tail := by
  induction ts generalizing bs runs with
  | nil => cases runs <;> simp [readBody,body]
  | cons t ts ih =>
    constructor
    · intro hit
      rw [readBody] at hit
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at hit
      obtain ⟨⟨gs,rest⟩,got,⟨rs,r⟩,res,eq⟩ := hit
      cases eq
      obtain ⟨valid,head,first⟩ := run_iff.mp got
      obtain ⟨all,tags,last⟩ := ih.mp res
      dsimp only at last
      refine ⟨List.forall_mem_cons.mpr ⟨valid,all⟩,by simp only [List.map_cons,head,tags],?_⟩
      simp only [first,last,body,List.flatMap_cons,List.append_assoc]
    · rintro ⟨all,tags,rfl⟩
      cases runs with
      | nil => contradiction
      | cons gs rs =>
        obtain ⟨valid,more⟩ := List.forall_mem_cons.mp all
        obtain ⟨rfl,rfl⟩ := List.cons.inj tags
        have next := ih.mpr ⟨more,rfl,rfl⟩
        rw [readBody,body,List.flatMap_cons,List.append_assoc,run_iff.mpr ⟨valid,rfl,rfl⟩]
        simp only [body] at next
        simp [next]

end RCompress.Container.Tiles.Blocks.Restart

namespace RCompress.Container.Tiles.Blocks.Restart
open Wire

variable {c d n : Nat} {runs : Plan} {bs tail : Bits}

theorem exact (ok : 4 ≤ c) :
    parse c d n bs = some (runs,tail) ↔
    Legal c d runs ∧ runs.length = n ∧ bs = wire c d runs ++ tail := by
  constructor
  · intro hit
    obtain ⟨⟨ts,rest⟩,head,bodyHit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨len,good,eq⟩ := tags_iff.mp head
    dsimp only at bodyHit
    obtain ⟨valid,rfl,prices⟩ := body_iff.mp bodyHit
    refine ⟨?_,by simpa using len,?_⟩
    · intro gs mem
      have tag := good _ (List.mem_map.mpr ⟨gs,mem,rfl⟩)
      unfold Tag.Fits describe at tag
      exact ⟨valid _ mem,Nat.lt_of_le_of_lt (Nat.zero_le _) tag.1,tag.2⟩
    · simp only [eq,prices,List.flatMap_map,wire,tags,List.append_assoc]
  · rintro ⟨good,rfl,rfl⟩
    refine Option.bind_eq_some_iff.mpr ⟨(runs.map describe,body c runs++tail),?_,?_⟩
    · apply tags_iff.mpr
      refine ⟨List.length_map _,?_,by simp [wire,tags,List.flatMap_map]⟩
      intro t mem
      obtain ⟨gs,hit,rfl⟩ := List.mem_map.mp mem
      exact (represents ok (good gs hit)).1
    · exact body_iff.mpr ⟨fun gs mem => (good gs mem).1,rfl,rfl⟩

theorem tagCost (d : Nat) (runs : Plan) :
    (tags d runs).length = runs.length*width d := by
  simp [tags,List.length_flatMap,writeTag,List.map_const']

def cost (c d : Nat) (gs : List Word) :=
  width d + price c gs.length (hits gs)

theorem total (ok : 4 ≤ c) (good : Legal c d runs) :
    (wire c d runs).length = (runs.map (cost c d)).sum := by
  rw [wire,List.length_append,tagCost]
  induction runs with
  | nil => simp [body]
  | cons gs rs ih =>
    obtain ⟨first,next⟩ := List.forall_mem_cons.mp good
    have h := ih next
    change _ + (emit (previous c) c gs ++ body c rs).length = _
    rw [List.length_append,priced ok first.1,List.length_cons,Nat.succ_mul,
      List.map_cons,List.sum_cons,cost,← h]
    omega

end RCompress.Container.Tiles.Blocks.Restart

namespace RCompress.Container.Tiles.Blocks.Restart
open Wire

def skip (c : Nat) (ts : List Tag) := (ts.map fun t => (t.info c).2).sum

def slice (c : Nat) (before : List Tag) (t : Tag) (bs : Bits) : Option (List Word) := do
  let segment := (bs.drop (skip c before)).take (t.info c).2
  if segment.length ≠ (t.info c).2 then none else
    let (gs,[]) ← readRun c t segment | none
    return gs

variable {c d : Nat} {runs : Plan}

theorem position (ok : 4 ≤ c) (good : Legal c d runs) :
    skip c (runs.map describe) = (body c runs).length := by
  induction runs with
  | nil => rfl
  | cons gs rs ih =>
    obtain ⟨first,more⟩ := List.forall_mem_cons.mp good
    change (describe gs |>.info c).2 + skip c (rs.map describe) =
      (emit (previous c) c gs ++ body c rs).length
    rw [ih more,List.length_append,(represents ok first).2]
    rfl

theorem access {before after : Plan} {xs : List Word} (ok : 4 ≤ c)
    (good : Legal c d (before++xs::after)) (tail : Bits) :
    slice c (before.map describe) (describe xs) (body c (before++xs::after) ++ tail) = some xs := by
  obtain ⟨left,right⟩ := List.forall_mem_append.mp good
  have admissible := (List.forall_mem_cons.mp right).1
  have len : ((describe xs).info c).2 = (emit (previous c) c xs).length := by
    rw [(represents ok admissible).2]
    rfl
  have eq : body c (before++xs::after) ++ tail =
      body c before ++ (emit (previous c) c xs ++ (body c after ++ tail)) := by
    simp [body,List.flatMap_append,List.append_assoc]
  have direct : readRun c (describe xs) (emit (previous c) c xs) = some (xs,[]) :=
    run_iff.mpr ⟨admissible.1,rfl,by rw [List.append_nil]⟩
  rw [slice,eq,position ok (d := d) left,len,List.drop_left,List.take_left]
  simp [direct]

end RCompress.Container.Tiles.Blocks.Restart
