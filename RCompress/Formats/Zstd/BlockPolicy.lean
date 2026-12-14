import RCompress.Formats.Zstd.DecodeBlocks
import RCompress.Formats.Zstd.SectionNormalize

namespace RCompress.Zstd.Compact
open Seq.Count

inductive AllowsPart (p : Rule) (c : Context) (old : Tracks) (history : Bytes) :
    Block → Bytes → Tracks → Prop where
  | raw {b out} : Plain b out → out.length ≤ blockLimit c.window → AllowsPart p c old history b out old
  | coded {b : Block} {a z pool book qs tables out r} :
      b.kind = 2 → b.payload = a ++ z →
      Literals.Section old.tree pool book a →
      Allows p old.tables qs tables z →
      Executes c old.repeats history pool qs out r → out.length ≤ blockLimit c.window →
      AllowsPart p c old history b out ⟨r,book,tables⟩

def step (p : Rule) (c : Context) (old : Tracks) (history : Bytes) (k : Nat) (b : Block) :
    Option (Bytes × Tracks) := do
  let cap := min k (blockLimit c.window)
  if b.kind = 2 then
    let (pool,tree,rest) ← Literals.read old.tree cap b.payload
    let (seqs,tables) ← interpret p old.tables rest
    let (out,r) ← executeIndexed c old.repeats history pool cap seqs
    return (out,⟨r,tree,tables⟩)
  else
    let out ← plainBlock cap b
    return (out,old)

variable {p : Rule} {c : Context} {old new : Tracks} {h out : Bytes} {b : Block} {k : Nat}

theorem step_iff :
    step p c old h k b = some (out,new) ↔ AllowsPart p c old h b out new ∧ out.length ≤ k := by
  constructor
  · intro got
    unfold step at got
    simp only [indexed_eq] at got
    split at got
    next kind =>
      obtain ⟨⟨pool,tree,rest⟩,lit,more⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨⟨seqs,tables⟩,sectionEq,last⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨⟨xs,r⟩,exe,done⟩ := Option.bind_eq_some_iff.mp last
      cases done
      obtain ⟨_,a,book,eq⟩ := Literals.exact_read.mp lit
      obtain ⟨ok,le⟩ := execute_iff.mp exe
      exact ⟨.coded kind eq book (section_iff.mp sectionEq) ok
        (Nat.le_trans le (Nat.min_le_right ..)),Nat.le_trans le (Nat.min_le_left ..)⟩
    next =>
      obtain ⟨xs,tag,done⟩ := Option.bind_eq_some_iff.mp got
      cases done
      obtain ⟨ok,le⟩ := (plain_exact ..).mp tag
      exact ⟨.raw ok (by omega),by omega⟩
  · rintro ⟨spec,le⟩
    cases spec with
    | raw raw cap =>
      have kind : b.kind ≠ 2 := by cases raw <;> simp
      have result := (plain_exact ..).mpr ⟨raw,Nat.le_min.mpr ⟨le,cap⟩⟩
      simp [step,kind,result]
    | @coded a z pool book qs tables out r kind eq lit codes run cap =>
      have admitted := Nat.le_min.mpr ⟨le,cap⟩
      have earlier : pool.length ≤ min k (blockLimit c.window) := by
        rw [run.account] at admitted;omega
      have first := (Literals.exact_read (xs := b.payload) (tail := z)).mpr ⟨earlier,a,lit,eq⟩
      simp only [step,indexed_eq,kind,↓reduceIte,first,Option.bind_eq_bind,Option.bind_some,
        Option.pure_def,section_iff.mpr codes,run.complete admitted]

theorem agrees (c : Context) (old : Tracks) (h : Bytes) (k : Nat) (b : Block) :
    step .firstByte c old h k b = part c old h k b := by
  simp only [step,unchanged,part]

end RCompress.Zstd.Compact
