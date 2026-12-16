import RCompress.Formats.Zstd.Reverse.MergePlanner

namespace RCompress.Zstd.Backward.Fuse
open LZ Wave Wave.Joint RCompress.Zstd.Seq

def assigned (r : Repeats) (ts : List Token) := fill ts (Anchor.values r ts)

variable {q : Search.Query} {x : Search.AnswerRow} {s : Search.Solver}
    {ts : List Token} {r t : Repeats} {xs ys : List Tagged}

theorem exchange (u : Bool) (eq : tokens xs = tokens ys) :
    Backward.price u xs + offsetPrice (offsets ys) =
    Backward.price u ys + offsetPrice (offsets xs) := by
  have len (zs : List Tagged) : (offsets zs).length = (Group.groups 0 (tokens zs)).length := by
    rw [← (shift 0 zs).1,List.length_map,(shift 0 zs).2]
  have a := len xs
  rw [eq] at a
  have cost := Anchor.offset a (len ys)
  rw [Backward.price,Backward.price,← agrees,← agrees,tagged,tagged,eq]
  omega

theorem endpoint (ok : ReadyQuery q) (seen : x ∈ s.solve q) :
    Search.last q x = anchor q.start (asks 0 x.tokens) := by
  have solution := s.answer ok.wide ok.small
  have hit := Search.selected seen
  have good := (recovery ok seen).1
  have valid := solution.valid _ hit
  obtain ⟨bare,run,price⟩ := Search.unpack valid q.task.work.sound
  have old := erase run
  rw [bare] at old
  have new := Anchor.assign ok.diff good.legal good.2.2
  obtain ⟨newRun,newFields⟩ := recover_path new
  let zs := assigned q.start x.tokens
  let u := Wave.Alphabet.single q.task.source
  have same : tokens zs = x.tokens := tokens_fill ..
  have balance := exchange u (bare.trans same.symm)
  have fields : offsets zs = Anchor.predict q.start (asks 0 x.tokens) := newFields
  rw [fields] at balance
  have low := (Anchor.bracket old).1
  have cheap : Backward.price u zs ≤ x.price.1 := by
    have eq : Backward.price u (Search.spell x) = x.price.1 := price
    omega
  obtain ⟨inside,_,_,prog,tasks,len⟩ := valid
  have possible : Attained q.engine q.task.work.routes q.task.width q.task.work.cap
      (Backward.price u zs,x.price.2) :=
    ⟨_,inside,(Search.exact good.legal).mpr ⟨_,_,same,newRun,rfl⟩,_,prog,_,tasks,len⟩
  have best := solution.exact.mp (List.mem_map.mpr ⟨x,hit,rfl⟩)
  have exactPrice : Backward.price u zs = x.price.1 :=
    congrArg Prod.fst (best.2 _ possible ⟨cheap,Nat.le_refl _⟩)
  rw [exactPrice,show Backward.price u (Search.spell x) = x.price.1 from price] at balance
  exact (Anchor.forced old (Nat.add_left_cancel balance.symm)).2

end RCompress.Zstd.Backward.Fuse
