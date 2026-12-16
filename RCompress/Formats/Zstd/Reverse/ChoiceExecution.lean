import RCompress.Formats.Zstd.Reverse.ChoiceComplete
import RCompress.Formats.Zstd.Joint.BitSearch

namespace RCompress.Zstd.Backward.Search
open LZ Wave Wave.Joint

structure Query where
  task : Zstd.Joined.Request
  start : Repeats
  deriving Repr

def Query.engine (r : Query) :=
  tariff (Wave.Alphabet.single r.task.source) r.task.source.length r.start

abbrev AnswerRow := Solution State Nat

def view (x : AnswerRow) : Price := (x.price.1/8,x.price.2)

def spell (x : AnswerRow) := path x.tokens x.code
def payload (x : AnswerRow) := Backward.body (spell x)

def last (r : Query) (x : AnswerRow) :=
  (Backward.run r.start 0 (spell x)).getD r.start

def offer (old : Tracks) (r : Query) (x : AnswerRow) : Group.Offer :=
  ⟨payload x,⟨last r x,old.tree,Group.tables old.tables (commands 0 (spell x))⟩⟩

variable {r : Query} {domain : Domain} {x : AnswerRow}

def Valid (r : Query) (domain : Domain) (x : AnswerRow) :=
  Real r.engine domain r.task.width r.task.work.cap x

theorem unpack (ok : Valid r domain x) (legal : Sound domain Group.limits [] r.task.source) :
    tokens (spell x) = x.tokens ∧ Runs r.start 0 (spell x) (last r x) ∧
    Backward.price (Wave.Alphabet.single r.task.source) (spell x) = x.price.1 := by
  have assignment := correct (legal _ ok.1) ok.2.1 ok.2.2.1
  obtain ⟨⟨t,steps⟩,price⟩ := assignment
  have run : Backward.run r.start 0 (spell x) = some t := exact_run.mpr steps
  rw [last,run,Option.getD_some]
  exact ⟨(recover ok.2.1).1,steps,price⟩

theorem delivery (ok : Valid r domain x) (legal : Sound domain Group.limits [] r.task.source)
    (small : r.task.source.length ≤ 131072) (old : Tracks) :
    (offer old r x).Sound {old with repeats := r.start} r.task.source ∧
    (payload x).length = (view x).1 ∧ x.run r.task.width r.task.work.cap [] = some r.task.source := by
  obtain ⟨eq,live,cost⟩ := unpack ok legal
  have src : Expands Group.limits [] (tokens (spell x)) r.task.source := eq.symm ▸ legal _ ok.1
  have size := stored src live small
  rw [cost] at size
  exact ⟨ready src live small _,size.symm,(Real.execute ok (legal _ ok.1)).1⟩

end RCompress.Zstd.Backward.Search
