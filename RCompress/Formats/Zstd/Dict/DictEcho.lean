import RCompress.Formats.Zstd.Dict.DictCopy

namespace RCompress.Zstd.Dict.Echo

def overhead (id n : Nat) (hash : Bool) := 12+Dict.price id+price n+4*hash.toNat

def build (id distance n : Nat) (data : Bytes) (hash : Bool) : Option (Bytes × Bytes) := do
  let c := context id distance data
  if 0 < distance ∧ distance ≤ data.length ∧ 3 ≤ n ∧ n ≤ 131072 then
    let dict ← write .inclusive c compact standard.tables compact_ok
    let wire ← transmit id standard.tables .store (code n) hash (target data distance n)
    return (dict,wire)
  else none

structure Ready (id distance n : Nat) (data : Bytes) : Prop where
  low : 0 < id
  high : id < 2^32
  position : 0 < distance
  field : distance < 2^32
  inside : distance ≤ data.length
  dictionary : 8 ≤ data.length
  least : 3 ≤ n
  maximum : n ≤ 131072

variable {id distance n : Nat} {data raw wire dict : Bytes} {hash : Bool}

theorem legal (ok : Ready id distance n data) (rule : WindowRule) (k : Nat) :
    (context id distance data).admissible rule k := by
  have fit : (context id distance data).admissible .inclusive compact.size := by
    rw [portable]
    refine ⟨⟨ok.low,ok.high,?_,ok.field,?_⟩,?_,?_⟩
    · exact (by decide : 1 < 2^32)
    · exact (by decide : 8 < 2^32)
    · exact ⟨Nat.zero_lt_succ _,ok.position,(by decide : 0 < 8)⟩
    · have := ok.dictionary;have := ok.inside
      simp only [Content.high,context];omega
  exact freely fit _ _

theorem written (ok : Ready id distance n data)
    (pay : payload standard.tables .store (code n) = some raw) (hash : Bool) :
    build id distance n data hash =
      some ((context id distance data).emit compact,
        frame id [lastBlock raw] hash (target data distance n)) := by
  simp only [build,ok.position,ok.inside,ok.least,ok.maximum,and_self,↓reduceIte,write,legal ok,
    transmit,pay,Option.map_some,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

theorem admitted (id distance n : Nat) (data : Bytes) (hash : Bool) :
    (∃ pair, build id distance n data hash = some pair) ↔ Ready id distance n data := by
  constructor
  · rintro ⟨_,hit⟩
    dsimp only [build] at hit;split at hit
    next scope =>
      obtain ⟨_,got,_⟩ := Option.bind_eq_some_iff.mp hit
      rw [write] at got;split at got
      next yes =>
        obtain ⟨bounds,_,length⟩ := (portable ..).mp yes
        have len : max 1 (max distance 8) ≤ data.length := length
        exact ⟨bounds.1,bounds.2.1,scope.1,bounds.2.2.2.1,scope.2.1,by omega,scope.2.2.1,scope.2.2.2⟩
      next => contradiction
    next => contradiction
  · intro ok
    obtain ⟨_,pay,_⟩ := ready ok.least ok.maximum
    exact ⟨_,written ok pay hash⟩

theorem delivered (hit : build id distance n data hash = some (dict,wire)) :
    dict.length = 89+data.length ∧ wire.length = overhead id n hash ∧
    ∀ rule k parts, List.flatten parts = wire →
      (recover rule k dict parts = some (target data distance n) ↔ n ≤ k) := by
  have ok := (admitted ..).mp ⟨_,hit⟩
  obtain ⟨raw,pay,len⟩ := ready ok.least ok.maximum
  rw [written ok pay hash] at hit
  cases hit
  refine ⟨compact_length _,?_,fun rule k parts eq => ?_⟩
  · rw [lengthOf,body,List.flatMap_singleton,Block.length]
    change 6+Dict.price id+(3+raw.length)+4*hash.toNat = _
    rw [len,overhead];omega
  · have t := echo ok.position ok.inside ok.least ok.maximum id rule
    have encoded : write rule (context id distance data) compact standard.tables compact_ok =
        some ((context id distance data).emit compact) := by rw [write,ite_eq_left (legal ok _ _)]
    have post : transmit id standard.tables .store (code n) hash (target data distance n) =
        some (frame id [lastBlock raw] hash (target data distance n)) := by rw [transmit,pay];rfl
    rw [endToEnd compact_ok encoded t post parts eq]
    simp [target,LZ.periodic]

theorem bounded (hit : build id distance n data hash = some (dict,wire)) :
    wire.length ≤ 21 + 4*hash.toNat := by
  have ok := (admitted ..).mp ⟨_,hit⟩
  have le := extraCap ok.least ok.maximum
  have tagCost : Dict.price id ≤ 4 := by
    simp only [Dict.price,frameHeader,Descriptor.dictBytes,tag]
    grind
  rw [(delivered hit).2.1,overhead,price];omega

end RCompress.Zstd.Dict.Echo
