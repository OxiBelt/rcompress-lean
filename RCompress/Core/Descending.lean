import RCompress.Core.Writer

namespace RCompress.Wire

/-- A byte sink which grows toward earlier addresses. The pending bits
    are the low end of the already encoded suffix. -/
structure Descending where
  rest : Reservoir
  output : Bytes
  deriving Repr, BEq

namespace Descending

def bits (s : Descending) := s.rest.bits ++ unpack s.output

def Valid (s : Descending) := s.rest.Valid

def Ready (s : Descending) := s.Valid ∧ s.rest.size < 8

def spill (s : Descending) : Descending :=
  let k := s.rest.size-8
  let scale := 2^k
  ⟨⟨s.rest.data%scale,k⟩,UInt8.ofNat (s.rest.data/scale) :: s.output⟩

variable {s : Descending} {r : Reservoir}

theorem spill_ok (ok : s.Valid) (full : 8 ≤ s.rest.size) :
    s.spill.Valid ∧ s.spill.bits = s.bits := by
  let k := s.rest.size-8
  let x := s.rest.data/2^k
  let high : Reservoir := ⟨x,8⟩
  have hit : s.rest.pull k = some (s.rest.data%2^k,high) := by
    rw [Reservoir.pull,ite_eq_left (show k ≤ s.rest.size by unfold k;omega)]
    change some (_,Reservoir.mk x (s.rest.size-k)) = _
    rw [show s.rest.size-k = 8 by unfold k;omega]
  obtain ⟨v,_,low⟩ := Reservoir.pull_valid ok hit
  have bottom : s.spill.rest.Valid := low
  have join : s.spill.rest.join high = s.rest := by
    change Reservoir.mk (s.rest.data % 2^k + 2^k*(s.rest.data / 2^k)) (k+8) = _
    rw [Nat.mod_add_div,show k+8 = s.rest.size by unfold k;omega]
  have eq := Reservoir.join_bits bottom v
  rw [join] at eq
  have word : octet (UInt8.ofNat x) = high.bits := by
    have fit : x < 256 := v
    rw [octet,UInt8.toNat_ofNat',Nat.mod_eq_of_lt fit];rfl
  refine ⟨bottom,?_⟩
  change s.spill.rest.bits ++ unpack (UInt8.ofNat x :: s.output) = s.rest.bits ++ unpack s.output
  rw [unpack_cons,word,eq,List.append_assoc]

def drain (s : Descending) : Descending :=
  if s.rest.size < 8 then s else drain s.spill
termination_by s.rest.size
decreasing_by simp [spill];omega

theorem drained {s : Descending} (ok : s.Valid) : s.drain.Ready ∧ s.drain.bits = s.bits ∧
    s.drain.rest.size = s.rest.size%8 ∧
    s.drain.output.length = s.output.length + s.rest.size/8 := by
  rw [drain]
  split
  next small =>
    exact ⟨⟨ok,small⟩,rfl,(Nat.mod_eq_of_lt small).symm,by omega⟩
  next big =>
    obtain ⟨next,eq⟩ := spill_ok ok (by omega)
    obtain ⟨ready,same,left,len⟩ := drained next
    change s.spill.drain.rest.size = (s.rest.size-8)%8 at left
    change s.spill.drain.output.length = s.output.length + 1 + (s.rest.size-8)/8 at len
    exact ⟨ready,same.trans eq,by omega,by omega⟩
termination_by s.rest.size
decreasing_by simp [spill];omega

def prepend (s : Descending) (r : Reservoir) := drain ⟨r.join s.rest,s.output⟩

theorem prepend_ok (ok : s.Ready) (valid : r.Valid) :
    (s.prepend r).Ready ∧ (s.prepend r).bits = r.bits ++ s.bits ∧
    (s.prepend r).output.length = s.output.length + (r.size+s.rest.size)/8 := by
  have joined : Valid ⟨r.join s.rest,s.output⟩ := Reservoir.join_valid valid ok.1
  have fact := drained joined
  refine ⟨fact.1,?_,fact.2.2.2⟩
  rw [prepend,fact.2.1,bits,bits]
  simp only [Reservoir.join_bits valid ok.1,List.append_assoc]

theorem capacity (ok : s.Ready) (valid : r.Valid) {w : Nat} (cap : r.size ≤ w) :
    (r.join s.rest).size ≤ w+7 ∧
    (s.prepend r).output.length - s.output.length ≤ (w+7)/8 := by
  have small := ok.2
  have range : r.size+s.rest.size ≤ w+7 := by omega
  refine ⟨range,?_⟩
  rw [(prepend_ok ok valid).2.2];omega

end Descending
end RCompress.Wire
