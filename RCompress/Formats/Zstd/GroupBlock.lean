import RCompress.Formats.Zstd.GroupSection
import RCompress.Formats.Zstd.LiteralEncode
import RCompress.Formats.Zstd.Decoder

namespace RCompress.Zstd.Group

structure Offer where
  payload : Bytes
  next : Tracks

def Offer.block (o : Offer) (last : Bool) : Block :=
  ⟨last,2,o.payload.length,o.payload⟩

/-- A semantically correct offer can still be too large to transmit.
    The selector below establishes the block size limit. -/
def Offer.Sound (o : Offer) (old : Tracks) (xs : Bytes) :=
  ∀ rule h flag, Part (ctx rule) old h (o.block flag) xs o.next

structure Engine where
  propose : Tracks → Bytes → Offer
  correct : ∀ old xs, xs.length ≤ 131072 → (propose old xs).Sound old xs

def propose (src : Source) (enabled : Bool) (old : Tracks) (xs : Bytes) : Offer :=
  let ts := src.tokens xs
  let qs := groups 0 ts
  let values := optimize enabled old.repeats qs
  ⟨Literals.store (pool ts) ++ pack values,
    ⟨endpoint old.repeats qs,old.tree,tables old.tables qs⟩⟩

theorem propose_ok (src : Source) (enabled : Bool) (old : Tracks) (xs : Bytes)
    (bound : xs.length ≤ 131072) : (propose src enabled old xs).Sound old xs := by
  intro rule h last
  have direct := projected src rule old.repeats h bound
  obtain ⟨run,_,wire,_,_⟩ := section_ok enabled old.tables direct bound
  have lit : (literals src xs).length ≤ 131072 := by have := count direct;omega
  exact .coded rfl rfl (Literals.store_spec old.tree lit) wire run bound

def engine (src : Source) (enabled : Bool) : Engine :=
  ⟨propose src enabled,propose_ok src enabled⟩

/-- Universal comparison across independently evolving states. -/
def Covers (a b : Engine) :=
  ∀ (s t : Tracks) (xs : Bytes), xs.length ≤ 131072 →
    (a.propose s xs).payload.length ≤ (b.propose t xs).payload.length

theorem explicit_bound (src : Source) (enabled : Bool) :
    Covers (engine src enabled) (engine src false) := by
  intro s t xs le
  have sem := projected src .rfc s.repeats [] le
  have smaller := (section_ok enabled s.tables sem le).2.2.2.1
  change (Literals.store (literals src xs) ++
      pack (optimize enabled s.repeats (sequences src xs))).length ≤
    (Literals.store (literals src xs) ++ pack (sequences src xs)).length
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add_left smaller _

def prefer (a b : Offer) : Offer := if b.payload.length < a.payload.length then b else a

def portfolio (a b : Engine) : Engine where
  propose s xs := prefer (a.propose s xs) (b.propose s xs)
  correct := by
    intro s xs le
    rw [prefer]
    split
    · exact b.correct s xs le
    · exact a.correct s xs le

theorem portfolio_size (a b : Engine) (s : Tracks) (xs : Bytes) :
    ((portfolio a b).propose s xs).payload.length =
      min (a.propose s xs).payload.length (b.propose s xs).payload.length := by
  simp only [portfolio,prefer]
  split <;> omega

theorem portfolio_bound {a b base : Engine} (h : Covers a base ∨ Covers b base) :
    Covers (portfolio a b) base := by
  intro s t xs le
  rw [portfolio_size]
  rcases h with l | r
  · exact Nat.le_trans (Nat.min_le_left ..) (l s t xs le)
  · exact Nat.le_trans (Nat.min_le_right ..) (r s t xs le)

def choose (old : Tracks) (xs : Bytes) (last : Bool) (o : Offer) : Block × Tracks :=
  let baseline := selectBlock last xs
  if o.payload.length < baseline.payload.length then (o.block last,o.next)
  else (baseline,old)

def pick (e : Engine) (old : Tracks) (xs : Bytes) (last : Bool) :=
  choose old xs last (e.propose old xs)

theorem pick_size (e : Engine) (old : Tracks) (xs : Bytes) (last : Bool) :
    (pick e old xs last).1.bytes.length = 3 +
      min (selectBlock last xs).payload.length (e.propose old xs).payload.length := by
  rw [Block.length]
  simp only [pick,choose]
  split <;> simp only [Offer.block] <;> omega

theorem pick_bound (e : Engine) (old : Tracks) (xs : Bytes) (last : Bool) :
    (pick e old xs last).1.bytes.length ≤ 3 + xs.length := by
  have le := select_no_larger last xs
  rw [Block.length] at le
  rw [pick_size]
  omega

theorem pick_mono {e f : Engine} (h : Covers e f) (s t : Tracks) (xs : Bytes)
    (last : Bool) (small : xs.length ≤ 131072) :
    (pick e s xs last).1.bytes.length ≤ (pick f t xs last).1.bytes.length := by
  rw [pick_size,pick_size]
  have := h s t xs small
  omega

theorem pick_ok (e : Engine) (old : Tracks) (xs : Bytes) (last : Bool)
    (bound : xs.length ≤ 131072) (rule : WindowRule) (h : Bytes) :
    let chosen := pick e old xs last
    chosen.1.Valid 131072 ∧ chosen.1.last = last ∧
    Part (ctx rule) old h chosen.1 xs chosen.2 := by
  have shrink := select_no_larger last xs
  rw [Block.length] at shrink
  simp only [pick,choose]
  split
  next short =>
    refine ⟨?_,rfl,e.correct old xs bound rule h last⟩
    simp [Block.Valid,Offer.block,Block.extent,blockLimit]
    omega
  next =>
    exact ⟨select_valid last bound,select_last ..,.raw (select_plain last xs) bound⟩

end RCompress.Zstd.Group
