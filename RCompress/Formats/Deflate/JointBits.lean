import RCompress.Formats.Deflate.JointWire

namespace RCompress.Deflate.JointFixed
open LZ LZ.Wave Joint

/-- Preserve the actual emitted token path for cost accounting.
    The direct execution partition is independent of the coding. -/
def Physical (r : Request) (wire : Bytes) (ts : List Token) (bits issues : Nat) :=
  Spelling r.history r.source wire ts bits ∧
    ∃ ops, Rebase.Program r.work.cap ts ops ∧
      ∃ us, Schedule [Direct.mode r.width] ops us ∧ us.length = issues

def BitPrice (r : Request) (q : Price) :=
  ∃ wire ts, Physical r wire ts q.1 q.2

def BestBits (r : Request) (q : Price) :=
  BitPrice r q ∧ ∀ z, BitPrice r z → Under z q → z = q

variable {r : Request} {q : Price} {m : Method} {x : Flat.Entry} {ts : List Token}
    {wire : Bytes} {b k : Nat}

theorem price_iff : coding.Prices ts b ↔ fixedBits ts = b := by
  rw [coding,Flat.price,Shortest.total]

theorem independent :
    BitPrice r q ↔ Attained coding (fun ts => Expands limits r.history ts r.source)
      r.width r.work.cap q := by
  constructor
  · rintro ⟨bytes,tokens,spell,plan⟩
    have ⟨_,_,_,valid,_⟩ := spell
    exact ⟨_,valid,price_iff.mpr spell.size.1.symm,plan⟩
  · rintro ⟨tokens,valid,price,plan⟩
    exact ⟨_,tokens,by rw [← price_iff.mp price];exact encoded valid,plan⟩

theorem realized (wide : 0 < r.width) (hit : x ∈ r.solutions m) :
    Physical r (write x) x.tokens x.price.1 x.price.2 := by
  obtain ⟨_,_,_,program,legal,amount⟩ := (Request.answer wide m).valid _ hit
  exact ⟨Request.spelling wide hit,_,program,_,legal,amount⟩

theorem bit_frontier (wide : 0 < r.width) (deep : r.work.Full) :
    q ∈ (r.solutions m).map Solution.price ↔ BestBits r q := by
  rw [(Request.global wide deep m).exact]
  simp only [Efficient,BestBits,independent]

theorem covers (wide : 0 < r.width) (deep : r.work.Full)
    (legal : Physical r wire ts b k) (m : Method) :
    ∃ z ∈ r.solutions m, z.price.1 ≤ b ∧ z.price.2 ≤ k :=
  (Request.global wide deep m).covers (b,k) (independent.mp ⟨wire,ts,legal⟩)

end RCompress.Deflate.JointFixed

namespace RCompress.Deflate.JointFixed
open LZ LZ.Wave Joint

variable {r : Request} {wire : Bytes} {m : Method} {ts : List Token} {b : Nat}

theorem any (wide : 0 < r.width) (full : r.work.cap = 32768)
    (spell : Spelling r.history r.source wire ts b) :
    ∃ k, Physical r wire ts b k := by
  have ⟨_,_,_,valid,_⟩ := spell
  have space : Rebase.required ts ≤ r.work.cap := by rw [full];exact Rebase.window valid
  have prog := Rebase.maximal valid space
  have ok := Direct.live (prog.read valid) wide
  exact ⟨_,spell,_,prog,_,(Direct.optimal ok).1,rfl⟩

theorem bits_minimum (wide : 0 < r.width) (deep : r.work.Full)
    (full : r.work.cap = 32768) (m : Method) :
    ((r.solutions m).map (fun x => x.price.1)).min? =
      some (fixedBits (LZ.best limits r.history r.source fixedBits)) := by
  let ts := LZ.best limits r.history r.source fixedBits
  have live : Expands limits r.history ts r.source := LZ.best_valid ..
  obtain ⟨k,existsWire⟩ := any wide full (encoded live)
  obtain ⟨x,mem,le,_⟩ := covers wide deep existsWire m
  have lower (z : Flat.Entry) (seen : z ∈ r.solutions m) : fixedBits ts ≤ z.price.1 := by
    have ⟨ok,eq⟩ := Request.projection wide seen
    rw [eq]
    exact LZ.best_min _ ok
  rw [List.min?_eq_some_iff]
  refine ⟨List.mem_map.mpr ⟨x,mem,Nat.le_antisymm le (lower x mem)⟩,?_⟩
  intro b h
  obtain ⟨z,hit,rfl⟩ := List.mem_map.mp h
  exact lower z hit

end RCompress.Deflate.JointFixed
