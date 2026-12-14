import RCompress.Cost.ForecastInputs

namespace RCompress.Zstd.Compact.Challenge
open Wire.Observation

def target (m : Nat) : Witness where
  size := max (m+7) 1043
  atByte i :=
    if i = 0 then 14 else if i = 1 then 1
    else if i = 3 then UInt8.ofNat (m/4)
    else if i = 4 then UInt8.ofNat (m/1024)
    else if i = 5+m then 128 else if i = 6+m then 1 else 0

/-- Heading 0e 01 00 01 11, then 17,412 zero octets,
    followed by a two-byte sequence count of one. -/
def large := target 17412
def small := target 12

def required : List (Nat × UInt8) :=
  [(0,0),(2,64),(3,0),(4,16),(17417,0),(17418,128)]

def wider := (1,0)::required

def precise : List (Nat × UInt8) :=
  [(0,0),(1,64),(2,4),(3,2),(4,1),(17,0),(18,128)]

def tests (good check : Witness → Bool) (x : Witness) (edits : List (Nat × UInt8)) :=
  edits.all fun e =>
    let y := x.edit e.1 e.2
    good y && check y

theorem force {good : Bytes → Prop} {α : Type} {f : Bytes → α} {x : Witness} {s : List Nat}
    (cert : Within good f x.bytes s) (edits : List (Nat × UInt8))
    {valid change : Witness → Bool} (sane : ∀ y, valid y = true → good y.bytes)
    (distinct : ∀ y, change y = true → f y.bytes ≠ f x.bytes)
    (all : tests valid change x edits = true) :
    edits.map Prod.fst ⊆ s := by
  intro i mem
  obtain ⟨⟨k,b⟩,hit,rfl⟩ := List.mem_map.mp mem
  obtain ⟨ok,diff⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ hit)
  exact Witness.necessary cert (sane (x.edit k b) ok) (distinct _ diff)

def room (x : Witness) := decide (x.size ≤ 131072)
def ready (x : Witness) := room x && checked x
def stays (x : Witness) := score x == 0

theorem space (x : Witness) (ok : room x = true) : physical x.bytes := by
  rw [physical,Witness.length]
  exact of_decide_eq_true ok

theorem sound (x : Witness) (ok : ready x = true) : cut x.bytes := by
  obtain ⟨size,hit⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨space x size,by rw [complete,hit]⟩

theorem baseline : ready large = true ∧ ready small = true ∧
    score large = 1 ∧ score small = 3 := by decide +kernel

theorem payload : tests room stays large wider = true := by decide +kernel
theorem control : tests ready stays large required = true := by decide +kernel
theorem exact : tests ready (fun y => score y != 3) small precise = true := by decide +kernel

end RCompress.Zstd.Compact.Challenge
