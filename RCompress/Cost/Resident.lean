import RCompress.Cost.TrackBounds

namespace RCompress.Zstd.Incremental
open Wire LZ SplitReplay

def Admitted (p : Policy) :=
  ∀ id d, chooseDictionary p id = some d → Limited d.tracks

theorem plain (p : Policy) (none : ∀ i, p.dictionary i = Option.none) : Admitted p := by
  intro id d hit
  rw [chooseDictionary] at hit
  split at hit
  · rw [none] at hit
    dsimp only at hit
    split at hit
    · cases hit;exact blank
    · contradiction
  · contradiction

theorem supplied (p : Policy) (d : Dictionary) (good : Limited d.tracks) :
    Admitted {p with dictionary := fun _ => some d} := by
  intro id x hit
  simp only [chooseDictionary] at hit
  split at hit
  · split at hit
    · cases hit;exact good
    · contradiction
  · contradiction

/-- This is a ghost invariant. Neither the original output list nor
    the proof witness for its digest is present in a suspended cursor. -/
def Normal (p : Policy) (budget : Nat) (q : State) :=
  q.left ≤ budget ∧ match q.mode with
  | .frames _ => True
  | .check v => v < 2^32
  | .payload ss =>
    ∃ h src t ring pre, ss = running h src t ring pre ∧
      src.window ≤ p.maxWindow ∧ ring.Growing src.ceiling pre ∧
      Limited t ∧ q.left + pre.length ≤ budget

variable {p : Policy} {n k : Nat} {q : State} {ys : Bytes}

theorem openingNormal (policy : Admitted p) (within : k ≤ n)
    {h : Option Header} (opened : begin p k h = some (q,ys)) : Normal p n q := by
  cases h with
  | none => cases opened;exact ⟨within,trivial⟩
  | some h =>
    obtain ⟨window,d,chosen,eq⟩ := begin_iff.mp opened
    cases eq
    exact ⟨within,h,source p h d,d.tracks,_,[],rfl,window,Ring.blank _,
      policy _ d chosen,within⟩

theorem verificationNormal (within : k ≤ n) {e a : Nat}
    (got : verify k e a = some (q,ys)) : Normal p n q := by
  rw [verify] at got
  split at got
  · cases got;exact ⟨within,trivial⟩
  · contradiction

theorem producedNormal {ss : Session} (valid : Normal p n ⟨k,.payload ss⟩)
    {b : Block} (got : produce k ss b = some (q,ys)) : Normal p n q := by
  obtain ⟨within,h,src,old,ring,pre,rfl,window,ok,before,le⟩ := valid
  change k ≤ n at within
  change k+pre.length ≤ n at le
  rw [produce_eq ok] at got
  obtain ⟨⟨data,t⟩,step,hit⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨m,advance,same⟩ := Option.map_eq_some_iff.mp hit
  cases same
  obtain ⟨act,len⟩ := part_iff.mp step
  have small : k-ys.length ≤ n := by omega
  rw [nextMode] at advance
  split at advance
  · rw [close] at advance
    split at advance
    · split at advance
      · cases advance;exact ⟨small,UInt32.toNat_lt _⟩
      · cases advance;exact ⟨small,trivial⟩
    · contradiction
  · cases advance
    have extended := ok.bulk ys.toArray
    rw [List.toList_toArray] at extended
    exact ⟨small,h,src,t,_,pre++ys,rfl,window,extended,limited act before,
      by dsimp only;rw [List.length_append];omega⟩

theorem normalEvent (admitted : Admitted p) (valid : Normal p n q) :
    ((machine p).reader q).Emits (fun z => Normal p n z.1) := by
  rcases q with ⟨k,mode⟩
  change (scanner p k mode).Emits _
  cases mode with
  | frames seen =>
    apply Scanner.Emits.embed
    apply Scanner.checked
    rintro a ⟨s,b⟩ hit
    exact openingNormal admitted valid.1 hit
  | check v =>
    apply Scanner.Emits.embed
    apply Scanner.Emits.embed
    apply Scanner.checked
    rintro a ⟨s,b⟩ hit
    exact verificationNormal valid.1 hit
  | payload ss =>
    apply Scanner.Emits.embed
    apply Scanner.Emits.embed
    apply Scanner.checked
    rintro a ⟨s,b⟩ hit
    exact producedNormal valid hit

theorem normalStep {c t : Cursor} {b : UInt8} (policy : Admitted p)
    (valid : Normal p n (owner c)) (got : (machine p).step c b = some (t,ys)) :
    Normal p n (owner t) := by
  have pass (q : State) (h : Normal p n q) (phase : Phase)
      (hit : Driver.settle q (((machine p).reader q).next phase b) = some (t,ys)) :
      Normal p n (owner t) := by
    cases eq : ((machine p).reader q).next phase b with
    | reject => rw [eq] at hit;contradiction
    | need st => rw [eq] at hit;cases hit;exact h
    | accept v =>
      obtain ⟨z,a⟩ := v
      rw [eq] at hit;cases hit
      exact normalEvent policy h phase b _ eq
  cases c with
  | fresh q =>
    obtain ⟨first,eq⟩ := (machine p).active q
    rw [Driver.step,Driver.startByte,eq] at got
    exact pass q valid first got
  | pending q st => exact pass q valid st got

theorem normalFeed {c t : Cursor} {xs : Bytes} (policy : Admitted p)
    (valid : Normal p n (owner c)) (got : (machine p).feed c xs = some (t,ys)) :
    Normal p n (owner t) := by
  induction xs generalizing c ys with
  | nil => cases got;exact valid
  | cons b bs ih =>
    rw [Driver.feed] at got
    obtain ⟨⟨_,_⟩,one,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨_,_⟩,rest,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    exact ih (normalStep policy valid one) rest

theorem normalStart (p : Policy) (budget : Nat) :
    Normal p budget (owner (initial budget)) := ⟨Nat.le_refl _,trivial⟩

theorem normalPull {c t : Cursor} {xs rest : Bytes} (policy : Admitted p)
    (valid : Normal p n (owner c)) (got : pull p c xs = some (t,ys,rest)) :
    Normal p n (owner t) := by
  obtain ⟨_,_,_,_,before⟩ := Driver.progress_pull got
  exact normalFeed policy valid before

theorem normalPacket {c t : Cursor} {xs : Bytes} (policy : Admitted p)
    (valid : Normal p n (owner c)) (got : packet p c xs = some (t,ys)) :
    Normal p n (owner t) := by
  rw [packet,Driver.packet_eq] at got
  exact normalFeed policy valid got

theorem memory {ss : Session} (valid : Normal p n ⟨k,.payload ss⟩) :
    ss.ring.cells.size ≤ min p.maxWindow ss.position ∧
    ss.position + k ≤ n ∧ ss.digest.tail.length ≤ 31 ∧ Limited ss.tracks := by
  obtain ⟨_,h,src,t,ring,data,rfl,cap,ok,prior,size⟩ := valid
  have len := ok.1.capacity
  have bound := ceiling_bound src
  simp only [running]
  change k + data.length ≤ n at size
  refine ⟨by omega,by omega,?_,prior⟩
  rw [digest]
  split
  · exact XXH.tail_bound _
  · exact Nat.zero_le _

end RCompress.Zstd.Incremental
