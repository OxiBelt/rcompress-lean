import RCompress.Formats.Zstd.Reverse.MergeGroups
import RCompress.Formats.Zstd.Reverse.MergeBinding

namespace RCompress.Zstd.Backward.Fuse
open LZ Anchor RCompress.Zstd.Quotient

def drop (ts us : List Token) := Joined.count ts-Joined.count us

def saving (ts us : List Token) :=
  drop ts us + drop ts us/8 + (amount (Joined.count ts)-amount (Joined.count us))

def emit (r : Repeats) (ts : List Token) :=
  Search.serialize (fold ts) (Anchor.values r (fold ts))

def offer (old : Tracks) (ts : List Token) : Group.Offer :=
  let r := old.repeats
  let us := fold ts
  let next := anchor r (asks 0 us)
  let tables := Group.tables old.tables (Anchor.groups r 0 us)
  ⟨emit r ts,⟨next,old.tree,tables⟩⟩

variable {ts us : List Token} {r t : Repeats} {v : Bytes} {vs : List Nat}

theorem Coalesces.priced (merge : Coalesces ts us)
    (ok : Expands Group.limits [] ts v) (fit : v.length ≤ 131072) (r : Repeats) :
    Anchor.quote r us + saving ts us ≤ Anchor.quote r ts := by
  have gain := (merge.entropy (r := r) (l := 0) ok (by simpa)).saved
  rw [Anchor.count,Anchor.count] at gain
  rw [Anchor.quote,Anchor.quote,merge.pool,saving,drop]
  omega

theorem real (diff : r.first ≠ r.second) (ok : Expands Group.limits [] ts v)
    (fit : v.length ≤ 131072) :
    Realizes r (asks 0 (fold ts)) (Anchor.values r (fold ts)) (anchor r (asks 0 (fold ts))) ∧
      (emit r ts).length = Anchor.quote r (fold ts) :=
  emits diff (equivalent ok fit) fit (done ts)

theorem smaller (diff : r.first ≠ r.second) (ok : Expands Group.limits [] ts v)
    (fit : v.length ≤ 131072) (assignment : Realizes r (asks 0 ts) vs t) :
    (emit r ts).length + saving ts (fold ts) ≤ (Search.serialize ts vs).length := by
  rw [(real diff ok fit).2]
  exact Nat.le_trans ((related ts).priced ok fit r) (interval ok assignment fit).1

theorem strictly (diff : r.first ≠ r.second) (ok : Expands Group.limits [] ts v)
    (fit : v.length ≤ 131072) (assignment : Realizes r (asks 0 ts) vs t) (bad : ¬normal ts) :
    (emit r ts).length < (Search.serialize ts vs).length := by
  have h := smaller diff ok fit assignment
  have := strict bad
  unfold saving drop at h
  omega

theorem sound {old : Tracks} (diff : old.repeats.first ≠ old.repeats.second)
    (ok : Expands Group.limits [] ts v) (fit : v.length ≤ 131072) :
    (offer old ts).Sound old v := by
  have assignment := (real diff ok fit).1
  have valid := equivalent ok fit
  let vs := Anchor.values old.repeats (fold ts)
  have run := (recover_path assignment).1
  have src : Expands Group.limits [] (tokens (fill (fold ts) vs)) v := by
    rw [tokens_fill];exact valid
  have good := ready src run fit old
  have eq := (recover_path assignment).2
  change offsets (fill (fold ts) vs) = vs at eq
  simp only [Search.wire,tagged,tokens_fill,eq] at good
  simpa only [offer,emit,spelling,vs,Anchor.values] using good

end RCompress.Zstd.Backward.Fuse
