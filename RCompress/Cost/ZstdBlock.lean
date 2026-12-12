import RCompress.Cost.ZstdChain
import RCompress.Formats.Zstd.GroupStream

namespace RCompress.Zstd.Estimate
open RCompress.Zstd.Seq LZ Bellman Wire Group

variable {h xs : Bytes} {d : Nat} {ts : List Token}

theorem copy_origin (ok : Copy h d xs) : xs ⊆ h := by
  intro b inOutput
  have eq : xs = periodic h d xs.length := by
    rw [periodic_eq_scalar ok.1 ok.2.1]
    exact ok.unique
  rw [eq,periodic] at inOutput
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp inOutput
  have live := (origin_safe ok.1 ok.2.1 i).2
  rw [lane,List.getElem?_eq_getElem live]
  exact List.getElem_mem live

theorem origin (path : Expands Group.limits h ts xs) : xs ⊆ h ++ pool ts := by
  induction path with
  | nil => simp
  | @cons h t ts a b step _ ih =>
    cases t with
    | lit c =>
      have eq : a = [c] := step
      subst a
      simp only [pool,List.filterMap_cons,List.append_assoc,List.cons_append,List.nil_append] at ih ⊢
      intro x mem
      rcases List.mem_cons.mp mem with yes | tail
      · exact List.mem_append.mpr (.inr (List.mem_cons.mpr (.inl yes)))
      · exact ih tail
    | copy d n =>
      have sub := copy_origin step.2.2
      have eq : pool (.copy d n :: ts) = pool ts := by simp [pool]
      rw [eq]
      intro x mem
      rcases List.mem_append.mp mem with yes | tail
      · exact List.mem_append.mpr (.inl (sub yes))
      · rcases List.mem_append.mp (ih tail) with older | later
        · exact List.mem_append.mpr (.inl ((List.mem_append.mp older).elim id (fun v => sub v)))
        · exact List.mem_append.mpr (.inr later)

theorem uniform (src : Source) (xs : Bytes) {b : UInt8} (flag : Bool)
    (same : literals src xs = List.replicate (literals src xs).length b) :
    (selectBlock flag xs).payload.length ≤ 1 := by
  have sub : xs ⊆ literals src xs := origin (src.valid xs)
  have eq : xs = List.replicate xs.length b :=
    List.eq_replicate_of_mem fun _ mem => List.eq_of_mem_replicate (same ▸ sub mem)
  have plain := Plain.rle flag xs.length b
  conv at plain => rhs;rw [← eq]
  have le := select_min plain flag
  rw [Block.length,Block.length] at le
  exact Nat.le_of_add_le_add_left le

theorem header_size (k n : Nat) :
    1 ≤ (Literals.rawHeader k n).length ∧ (Literals.rawHeader k n).length ≤ 3 := by
  unfold Literals.rawHeader
  split
  · simp [pack_length]
  · split <;> simp [pack_length]

theorem store_range (xs : Bytes) :
    1 ≤ (Literals.store xs).length ∧ (Literals.store xs).length ≤ xs.length + 3 := by
  have := header_size 0 xs.length
  have := header_size 1 xs.length
  unfold Literals.store
  split <;> simp only [List.length_append,List.length_singleton] <;> omega

theorem raw_when_better (src : Source) (flag : Bool) (xs : Bytes)
    (win : (Literals.store (literals src xs)).length < (selectBlock flag xs).payload.length) :
    (literals src xs).length + 1 ≤ (Literals.store (literals src xs)).length := by
  have pos := (store_range (literals src xs)).1
  rw [Literals.store]
  split
  next same =>
    have := uniform src xs flag same.2
    omega
  next =>
    rw [List.length_append]
    have := header_size 0 (literals src xs).length
    omega

theorem amount_size (n : Nat) :
    1 ≤ (writeAmount n).length ∧ (writeAmount n).length ≤ 3 := by
  rw [writeAmount]
  split
  · simp
  · split <;> simp

def trial (src : Source) (xs : Bytes) :=
  (Literals.store (literals src xs)).length + (Group.pack (sequences src xs)).length

theorem trial_length (src : Source) (s : Tracks) (xs : Bytes) :
    ((engine src false).propose s xs).payload.length = trial src xs := by
  simp [engine,propose,trial,Group.literals,sequences,optimize]

theorem pack_size {qs : List Sequence} (ne : qs ≠ []) (small : qs.length < 98048)
    {x : States} {bs : Bits} (hit : encodeChain defaults qs = some (x,bs)) :
    17+bs.length+17 ≤ 8*(Group.pack qs).length ∧
    8*(Group.pack qs).length ≤ 17+bs.length+40 := by
  have emits : encodePayload defaults qs = some (Reverse.finish (initBits defaults x ++ bs)) := by
    simp [encodePayload,hit]
  have := amount_size qs.length
  have init : (initBits defaults x).length = 17 := by
    simp only [initBits,List.length_append,high_length];rfl
  rw [(positive none ne small emits).2.2,List.length_append,List.length_append,List.length_singleton,
    Reverse.finish_size,List.length_append,init]
  omega

def score (src : Source) (xs : Bytes) := sum price (src.tokens xs)

theorem trial_bounds (src : Source) (flag : Bool) (small : xs.length ≤ 131072) :
    184*trial src xs ≤ score src xs + 1580 ∧
    (trial src xs < (selectBlock flag xs).payload.length →
      score src xs + 625 ≤ 200*trial src xs) := by
  have valid := projected src .rfc initial [] small
  have hi := (store_range (Group.literals src xs)).2
  have lo : trial src xs < (selectBlock flag xs).payload.length →
      (Group.literals src xs).length + 1 ≤ (Literals.store (Group.literals src xs)).length :=
    fun win => raw_when_better src flag xs (by unfold trial at win;omega)
  unfold trial at lo ⊢
  by_cases empty : sequences src xs = []
  · have full : xs.length = (Group.literals src xs).length := by simpa [empty] using valid.account
    have seed := select_no_larger flag xs
    rw [Block.length] at seed
    have cost : score src xs = 200*(Group.literals src xs).length := residue_only _ empty
    have one : (Group.pack (sequences src xs)).length = 1 := by simp [empty,Group.pack,writeAmount]
    omega
  · have size : (sequences src xs).length < 98048 :=
      Nat.lt_of_le_of_lt (charges src small).2.2 (by decide)
    obtain ⟨⟨x,bs⟩,run⟩ := default_chain empty
      (defaultable_execution (by decide : 131072 ≤ 2^29-4) rfl valid)
    have bytes := pack_size empty size run
    have agg := path_bound (ts := src.tokens xs) run (src.valid xs)
    change 23*(8*(Group.literals src xs).length+17+bs.length) ≤ score src xs+108 ∧
      score src xs ≤ 25*(8*(Group.literals src xs).length+17+bs.length) at agg
    omega

theorem bounded (a b : Source) (s t : Tracks) (flag : Bool) (opt : Bool)
    (small : xs.length ≤ 131072) (le : score a xs ≤ score b xs) :
    23*(pick (engine a opt) s xs flag).1.bytes.length ≤
      25*(pick (engine b false) t xs flag).1.bytes.length + 113 := by
  have fast := explicit_bound a opt s t xs small
  rw [trial_length] at fast
  rw [pick_size,pick_size,trial_length]
  by_cases wins : trial b xs < (selectBlock flag xs).payload.length
  · have major := (trial_bounds a flag small).1
    have minor := (trial_bounds b flag small).2 wins
    omega
  · omega

end RCompress.Zstd.Estimate
