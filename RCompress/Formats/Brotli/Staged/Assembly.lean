import RCompress.Formats.Brotli.Staged.StageBatch

namespace RCompress.Brotli.Staged
open Wire Wire.Script

structure Method where
  switching : Plan Category
  modes : Nat → Plan (List Nat)
  contexts : Nat → Nat → Plan (Array Nat)
  books : Nat → Nat → Plan (List Code)
  distances : Distances → Nat → Plan (List Code)

structure Price where
  category : Nat
  modes : Nat
  literalMap : Nat
  distanceMap : Nat
  literals : Nat
  commands : Nat
  distances : Nat

def Price.total (p : Price) :=
  p.distances+p.commands+p.literals+p.distanceMap+1+p.literalMap+1+p.modes+
    1+1+p.category+p.category+p.category

structure Works (a : Method) (flag : Bool) (w : Nat) (p : Price) : Prop where
  switch : Models w p.category a.switching category
  field : ∀ n, n ≤ 4 → Models w 1 (ask .nat (Grammar.field n)) (Grammar.field n)
  count : Models w 1 (ask .nat small) small
  modes : ∀ n, n ≤ 256 → Models w p.modes (a.modes n) (Grammar.fields 2 n)
  literalMap : ∀ n t, n ≤ 16384 → 1 ≤ t → t ≤ 256 →
    Models w p.literalMap (a.contexts n t) (contextMap n t)
  distanceMap : ∀ n t, n ≤ 1024 → 1 ≤ t → t ≤ 256 →
    Models w p.distanceMap (a.contexts n t) (contextMap n t)
  lit : ∀ n, n ≤ 256 → Models w p.literals (a.books 256 n) (Grammar.many (prefixCode 256) n)
  cmd : ∀ n, n ≤ 256 → Models w p.commands (a.books 704 n) (Grammar.many (prefixCode 704) n)
  dist : ∀ d : Distances, d.Physical → 2 ≤ d.cutoff 63 → d.cutoff 63 ≤ Limit.maximum flag →
    d.alphabet ≤ 1128 → ∀ n, n ≤ 256 → Models w p.distances (a.distances d n) (guarded d n)

def Method.plan (a : Method) (large : Bool) : Plan (Categories × Coding) := do
  let l ← a.switching
  let i ← a.switching
  let d ← a.switching
  let post ← ask .nat (Grammar.field 2)
  let direct ← ask .nat (Grammar.field 4)
  let p : Distances := ⟨post,direct * 2^post,large⟩
  let ms ← a.modes l.size
  let nl ← ask .nat small
  let lm ← a.contexts (64*l.size) nl
  let nd ← ask .nat small
  let dm ← a.contexts (4*d.size) nd
  let lit ← a.books 256 nl
  let commands ← a.books 704 i.size
  let dist ← a.distances p nd
  return (⟨l,i,d⟩,⟨p,ms.toArray,lm,dm,lit.toArray,commands.toArray,dist.toArray⟩)

theorem Works.model {a : Method} {large : Bool} {w : Nat} {p : Price} (ok : Works a large w p) :
    Models w p.total (a.plan large) (coding large) := by
  rw [Method.plan,coding,Price.total]
  apply ok.switch.bind
  intro l _ lOK
  have lc := (Limit.categoryRead (Grammar.run_append _ lOK [])).2.2.1
  apply ok.switch.bind
  intro i _ iOK
  have ic := (Limit.categoryRead (Grammar.run_append _ iOK [])).2.2.1
  apply ok.switch.bind
  intro d _ dOK
  have dc := (Limit.categoryRead (Grammar.run_append _ dOK [])).2.2.1
  apply (ok.field 2 (by decide)).bind
  intro post _ got
  have low := (Limit.field (Grammar.run_append _ got [])).1
  apply (ok.field 4 (by decide)).bind
  intro direct _ digit
  have high := (Limit.field (Grammar.run_append _ digit [])).1
  obtain ⟨physical,minimum,maximum,small⟩ := Limit.parameters low high large
  dsimp only
  apply (ok.modes _ lc).bind
  intro ms _ _
  apply ok.count.bind
  intro nl _ nt
  have litCap := small_bounds (Grammar.run_append _ nt [])
  apply (ok.literalMap (64*l.size) nl (by omega) litCap.1 litCap.2).bind
  intro lm _ _
  apply ok.count.bind
  intro nd _ dt
  have dCap := small_bounds (Grammar.run_append _ dt [])
  apply (ok.distanceMap (4*d.size) nd (by omega) dCap.1 dCap.2).bind
  intro dm _ _
  apply (ok.lit nl litCap.2).bind
  intro lit _ _
  apply (ok.cmd i.size ic).bind
  intro commands _ _
  exact finish (α := Categories × Coding) (ok.dist _ physical minimum maximum small nd dCap.2)
    (fun dist => (⟨l,i,d⟩,⟨⟨post,direct * 2^post,large⟩,ms.toArray,lm,dm,
      lit.toArray,commands.toArray,dist.toArray⟩))

end RCompress.Brotli.Staged
