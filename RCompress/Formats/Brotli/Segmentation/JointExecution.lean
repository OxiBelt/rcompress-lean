import RCompress.Formats.Brotli.Segmentation.DictionaryLanes
import RCompress.Formats.Shared.Stream

namespace RCompress.Brotli.Segment

namespace Lane

/-- Delegate history and LZ-prefix references to the established
    interpreter. Only the static dictionary branch needs the engine. -/
def transfer (impl : Engine) (e : Environment) (h : History) (v : Reference) (k : Nat) :
    Option History := do
  let span := h.available e.window+e.sources.lz.size
  if v.distance ≤ span then copy e h v k
  else if 4 ≤ v.length ∧ v.length ≤ 31 then
    let ds ← e.sources.order v.context
    let bytes ← search impl v.length ds (v.distance-span-1)
    if bytes.length ≤ k then return h.put bytes
    else none
  else none

def command (impl : Engine) (e : Environment) (h : History) (k : Nat) (op : Instruction) :=
  let after := h.put op.literals
  match op.reference with
  | none => some after
  | some ref => transfer impl e after ref (k-op.literals.length)

def decompress (impl : Engine) (s : Standard) := decodeWith (command impl) s.context (ordinary s) false

def shared (impl : Engine) (s : Standard) (large : Bool)
    (dict : Bytes) (limit : Nat) (xs : Bytes) : Option Bytes := do
  let file ← Shared.File.read large dict
  decodeWith (command impl) s.context (file.compile s) true limit xs

variable {impl : Engine}

theorem transferEq (ok : Correct impl) (e : Environment) (h : History) (v : Reference) (k : Nat) :
    transfer impl e h v k = copy e h v k := by
  rw [transfer]
  split
  · rfl
  next outside =>
    rw [copy]
    simp only [ite_eq_right (by omega : v.distance ≠ 0),ite_eq_right outside,searchEq ok,Nat.sub_sub]

theorem commandEq (ok : Correct impl) : command impl = issue := by
  funext e h k op
  simp only [command,issue,transferEq ok]
  cases op.reference <;> rfl

theorem streamEq (ok : Correct impl) : decodeWith (command impl) = decode := by
  rw [commandEq ok];rfl

theorem ordinaryEq (ok : Correct impl) (s : Standard) :
    decompress impl s = Brotli.decompress s := by rw [decompress,streamEq ok];rfl

theorem sharedEq (ok : Correct impl) : shared impl = Shared.decompress := by
  funext s large dict k xs
  rw [shared,streamEq ok];rfl

theorem exactStream (ok : Correct impl) {s : Standard} {xs out : Bytes} {k : Nat} :
    decompress impl s k xs = some out ↔
      out.length ≤ k ∧ Stream s.context (ordinary s) false xs out := by
  rw [ordinaryEq ok,Brotli.decompress,decode_iff]

theorem exactShared (ok : Correct impl) {s : Standard} {xs out dict : Bytes}
    {large : Bool} {k : Nat} :
    shared impl s large dict k xs = some out ↔ out.length ≤ k ∧ Shared.Represents s large dict xs out := by
  rw [sharedEq ok,Shared.decompress_iff]

end Lane

end RCompress.Brotli.Segment
