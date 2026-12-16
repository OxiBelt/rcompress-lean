import RCompress.Formats.Zstd.Joint.ContextSolver
import RCompress.Formats.Zstd.GroupBlock

namespace RCompress.Zstd.Joined.Stored
open LZ Wave Joint

/-- Frame emission only needs an answer for the original complete-path
    tariff. An optimizer may use different interior stopping prices. -/
structure Provider where
  solutions : Request → List (Solution Compact.Position Unit)
  answer : ∀ {r : Request}, 0 < r.width → r.source.length ≤ 131072 →
    Answer (Compact.program r).tariff r.work.routes r.width r.work.cap (solutions r)

namespace Provider

def search (s : Provider) (r : Request) := frontier (s.solutions r)

theorem delivered (s : Provider) {r : Request} {x : Solution Compact.Position Unit}
    (wide : 0 < r.width) (small : r.source.length ≤ 131072) (hit : x ∈ s.search r) :
    Expands Group.limits [] x.tokens r.source ∧
    (body x.tokens).length = (view x).1 ∧ x.run r.width r.work.cap [] = some r.source := by
  have ok := (s.answer wide small).valid x (Stored.selected hit)
  exact ⟨r.work.sound _ ok.1,(realized (Compact.accurate small) r.work.sound ok).2⟩

end Provider

def existing (s : Compact.Law) : Provider := ⟨s.solutions,s.answer⟩

instance : Coe Compact.Law Provider := ⟨existing⟩

end RCompress.Zstd.Joined.Stored

namespace RCompress.Zstd.Joined.Stored.Wire
open LZ LZ.Wave LZ.Wave.Joint

/-- Project one valid expansion, independent of how it was found. -/
def offer (old : Tracks) (ts : List Token) : Group.Offer :=
  let qs := Group.groups 0 ts
  ⟨body ts,⟨Group.endpoint old.repeats qs,old.tree,Group.tables old.tables qs⟩⟩

variable {ts : List Token} {v : Bytes} {r : Request} {x : Solution Compact.Position Unit}

theorem sound (ok : Expands Group.limits [] ts v) (small : v.length ≤ 131072) (old : Tracks) :
    (offer old ts).Sound old v := by
  intro rule h last
  have direct := Group.gather rule old.repeats (h := h) (a := []) (ok.older h) (by simpa)
  obtain ⟨run,_,wire,_,_⟩ := Group.section_ok false old.tables direct small
  have lit : (Group.pool ts).length ≤ 131072 := by
    have h := Group.count direct
    simp only [List.nil_append] at h
    omega
  exact .coded rfl rfl (Literals.store_spec old.tree lit) wire run small

theorem admissible (old : Tracks) (ts : List Token) (last : Bool) :
    ((offer old ts).block last).Valid 131072 ↔ (body ts).length ≤ 131072 := by
  simp [Block.Valid,offer,Group.Offer.block,Block.extent,blockLimit]

theorem bytes (old : Tracks) (ts : List Token) (last : Bool) :
    ((offer old ts).block last).bytes.length = 3 + (body ts).length := by
  rw [Block.length];rfl

theorem admit (s : Provider) (wide : 0 < r.width)
    (small : r.source.length ≤ 131072) (hit : x ∈ s.search r)
    (old : Tracks) (last : Bool) :
    let o := offer old x.tokens
    o.Sound old r.source ∧
      ((o.block last).Valid 131072 ↔ (view x).1 ≤ 131072) ∧
      (o.block last).bytes.length = 3 + (view x).1 := by
  have ⟨legal,price,_⟩ := s.delivered wide small hit
  exact ⟨sound legal small old,(admissible old x.tokens last).trans (by rw [price]),
    (bytes old x.tokens last).trans (by rw [price])⟩

theorem choose (ok : Expands Group.limits [] ts v) (small : v.length ≤ 131072)
    (old : Tracks) (last : Bool) (rule : WindowRule) (h : Bytes) :
    let b := Group.choose old v last (offer old ts)
    b.1.Valid 131072 ∧ b.1.last = last ∧ Part (Group.ctx rule) old h b.1 v b.2 ∧
    b.1.bytes.length = 3 + min (body ts).length (selectBlock last v).payload.length := by
  have low := select_no_larger last v
  rw [Block.length] at low
  have legal := sound ok small old
  simp only [Group.choose,show (offer old ts).payload = body ts by rfl]
  split
  next better =>
    exact ⟨(admissible ..).mpr (by omega),rfl,legal rule h last,
      by rw [bytes,Nat.min_eq_left (Nat.le_of_lt better)]⟩
  next =>
    exact ⟨select_valid last small,select_last ..,.raw (select_plain last v) small,
      by rw [Block.length,Nat.min_eq_right (by omega)]⟩

end RCompress.Zstd.Joined.Stored.Wire
