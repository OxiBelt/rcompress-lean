import RCompress.Formats.Brotli.Staged.StageBatch

namespace RCompress.Brotli.Staged
open Wire Wire.Script

def plan (large : Bool) : Plan (Categories × Coding) := do
  let l ← ask .category category
  let i ← ask .category category
  let d ← ask .category category
  let post ← ask .nat (Grammar.field 2)
  let direct ← ask .nat (Grammar.field 4)
  let p : Distances := ⟨post,direct * 2^post,large⟩
  let ms ← ask .modes (Grammar.fields 2 l.size)
  let nl ← ask .nat small
  let lm ← map (64*l.size) nl
  let nd ← ask .nat small
  let dm ← map (4*d.size) nd
  let lit ← repeated (ask .book (prefixCode 256)) [] nl
  let commands ← repeated (ask .book (prefixCode 704)) [] i.size
  let dist ← bookset p nd
  return (⟨l,i,d⟩,⟨p,ms.toArray,lm,dm,lit.toArray,commands.toArray,dist.toArray⟩)

def reads := 8 + (16384+3) + (1024+3) + 3*256

theorem model (large : Bool) : Models (width large) reads (plan large) (coding large) := by
  rw [plan,coding]
  apply cat.bind (m := reads-1)
  intro l _ lOK
  have lc := (Limit.categoryRead (Grammar.run_append _ lOK [])).2.2.1
  apply cat.bind (m := reads-2)
  intro i _ iOK
  have ic := (Limit.categoryRead (Grammar.run_append _ iOK [])).2.2.1
  apply cat.bind (m := reads-3)
  intro d _ dOK
  have dc := (Limit.categoryRead (Grammar.run_append _ dOK [])).2.2.1
  apply (field 2 (by decide)).bind (m := reads-4)
  intro post _ got
  have low := (Limit.field (Grammar.run_append _ got [])).1
  apply (field 4 (by decide)).bind (m := reads-5)
  intro direct _ digit
  have high := (Limit.field (Grammar.run_append _ digit [])).1
  obtain ⟨physical,minimum,maximum,small⟩ := Limit.parameters low high large
  dsimp only
  apply (modes lc).bind (m := reads-6)
  intro ms _ _
  apply few.bind (m := reads-7)
  intro nl _ nt
  have litCap := small_bounds (Grammar.run_append _ nt [])
  apply ((map_ok (n := 64*l.size) litCap.1 litCap.2).weaken (m := 16387) (by omega)).bind
    (m := 1+1027+768)
  intro lm _ _
  apply few.bind (m := 1027+768)
  intro nd _ dt
  have dCap := small_bounds (Grammar.run_append _ dt [])
  apply ((map_ok (n := 4*d.size) dCap.1 dCap.2).weaken (m := 1027) (by omega)).bind (m := 768)
  intro dm _ _
  apply ((grouped (by decide : 0 < 256) (by decide) nl).weaken litCap.2).bind (m := 512)
  intro lit _ _
  apply ((grouped (by decide : 0 < 704) (by decide) i.size).weaken ic).bind (m := 256)
  intro commands _ _
  apply Models.weaken _ dCap.2
  exact finish (α := Categories × Coding) (n := nd) physical (by omega) maximum small (fun dist =>
    (⟨l,i,d⟩,⟨⟨post,direct * 2^post,large⟩,ms.toArray,lm,dm,
      lit.toArray,commands.toArray,dist.toArray⟩))

def read (large : Bool) := Script.drive (width large) (plan large)

theorem exact (large : Bool) (parts : List Bits) :
    (read large parts).result = (coding large).run parts.flatten :=
  (model large).refines parts

theorem bound (large : Bool) (parts : List Bits) :
    let a := (read large parts).stats
    a.successes+a.misses ≤ 18190 + max 1 parts.length ∧
    a.saved ≤ (width large-1)*max 1 parts.length ∧ a.peak ≤ width large-1 :=
  ((model large).drive parts).calls

end RCompress.Brotli.Staged
