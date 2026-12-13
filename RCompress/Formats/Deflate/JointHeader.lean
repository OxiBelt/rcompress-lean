import RCompress.Algorithms.HeaderAll

namespace RCompress.Deflate.Describe.Joint
open RCompress.Deflate.Dynamic Wire PrefixCode

attribute [local irreducible] search

def input (b : Books) := b.literals ++ b.distances

def design (b : Books) := search (batches (input b))

def emit (b : Books) : Option Proposal := do
  let x ← design b
  prepare .complete b x.fields

variable {b : Books} {x : Choice} {m : Metadata} {bits : Bits}

theorem in_range (b : Books) : LengthsOK (batches (input b)) := by
  apply batch_values
  intro w mem
  have le := (List.mem_append.mp mem).elim (b.left.2 w) (b.right.2 w)
  exact Nat.lt_succ_of_le le

theorem from_bits (valid : HeaderSpec .complete b bits) :
    ∃ v, Candidate (batches (input b)) v ∧ v.price ≤ bits.length := by
  cases valid with
  | @trees m h data info _ _ widths _ =>
    obtain ⟨ok,rfl⟩ := meta_encoding.mp info
    obtain ⟨q,hit,less⟩ := quote_best widths
    refine ⟨⟨m.fields,14+3*m.fields.length+q.price⟩,⟨from_meta ok,q.price,?_,rfl⟩,?_⟩
    · exact Option.map_eq_some_iff.mpr ⟨q,hit,rfl⟩
    · rw [List.length_append,size_meta]
      exact Nat.add_le_add_left less _

theorem to_bits (count : CountsOK b) (legal : Legal .complete b.literals b.distances)
    (ok : Candidate (batches (input b)) x) :
    ∃ z, prepare .complete b x.fields = some z ∧ z.length = x.price := by
  obtain ⟨m,found,admit,eq⟩ := to_meta count ok.shape
  obtain ⟨n,fee,totalPrice⟩ := ok.cost
  obtain ⟨route,hit,rfl⟩ := Option.map_eq_some_iff.mp fee
  have precise : solve (prices m) (input b) = some route := by rw [prices,eq];exact hit
  refine ⟨⟨m,route⟩,?_,?_⟩
  · simp [prepare,found,admit,legal,quote_eq,← show input b = b.literals ++ b.distances from rfl,precise]
  · simp [Proposal.length,eq,totalPrice]

theorem against (count : CountsOK b) (legal : Legal .complete b.literals b.distances)
    (other : HeaderSpec .complete b bits) :
    ∃ z, emit b = some z ∧ HeaderSpec .complete b z.bits ∧ z.bits.length ≤ bits.length := by
  obtain ⟨v,valid,price⟩ := from_bits other
  obtain ⟨choice,hit,ok,le⟩ := optimal (in_range b) v valid
  obtain ⟨z,got,fee⟩ := to_bits count legal ok
  have result := prepared got
  exact ⟨z,by simp [emit,design,hit,got],result.1,by rw [result.2.1,fee];omega⟩

def bitsOf (b : Books) := ((emit b).map Proposal.bits).getD []

theorem certified (count : CountsOK b) (legal : Legal .complete b.literals b.distances) :
    HeaderSpec .complete b (bitsOf b) ∧
    ∀ other, HeaderSpec .complete b other → (bitsOf b).length ≤ other.length := by
  obtain ⟨_,_,baseline⟩ := write_exists count legal
  obtain ⟨z,eq,ok,_⟩ := against count legal baseline
  rw [bitsOf,eq,Option.map_some,Option.getD_some]
  refine ⟨ok,?_⟩
  intro bs valid
  obtain ⟨v,hit,_,le⟩ := against count legal valid
  rw [eq] at hit
  cases hit
  exact le

def coder : Coder := ⟨bitsOf,fun _ count valid => (certified count valid).1⟩

theorem no_larger (old : Coder) (count : CountsOK b)
    (legal : Legal .complete b.literals b.distances) :
    (coder.encode b).length ≤ (old.encode b).length :=
  (certified count legal).2 (old.encode b) (old.ok b count legal)

theorem block_size {h xs : Bytes} {ts : List LZ.Token}
    (ok : LZ.Expands limits h ts xs) (old : Coder) :
    (raw coder ts).length ≤ (raw old ts).length := by
  rw [Describe.size coder ok,Describe.size old ok]
  have := no_larger old (Training.counts ts) (Training.legal ts)
  omega

end RCompress.Deflate.Describe.Joint
