import RCompress.Pipeline.PacketFold

namespace RCompress.Brotli.Encode
open Wire

structure Candidate where
  mode : Config
  packets : List Packet
  books : Plan

def Candidate.Suitable (ps : List Phrase) (x : Candidate) :=
  (∃ t, Schedule x.mode.params {} ps x.packets t) ∧ x.books.Ready x.mode.params x.packets

def Candidate.price (w n : Nat) (x : Candidate) := sizeBits w x.mode n x.books x.packets
def Candidate.bytes (w n : Nat) (x : Candidate) := (x.price w n+7)/8

def Candidate.put (w n : Nat) (x : Candidate) :=
  Packed.write w x.mode n x.books.books x.packets

structure Pipeline (w : Nat) where
  solve : List Phrase → Option Candidate
  valid : legal w → ∀ ps, (∀ q ∈ ps, Feasible w q) →
    ∃ x, solve ps = some x ∧ x.Suitable ps

def baseline (w : Nat) (method : Method) (mode : Config) : Pipeline w where
  solve ps := do
    let qs := direct mode ps
    return ⟨mode,qs,← train method mode qs⟩
  valid width ps fit := by
    obtain ⟨t,sched⟩ := direct_ok width fit mode {}
    obtain ⟨x,hit,books⟩ := trained method sched
    exact ⟨⟨mode,direct mode ps,x⟩,by simp [hit],⟨t,sched⟩,books⟩

variable {w n : Nat} {src : Source w} {strategy : Pipeline w} {xs : Bytes}
  {x : Candidate} {ps : List Phrase}

theorem size (w n : Nat) (good : x.Suitable ps) : (x.put w n).length = x.bytes w n := by
  obtain ⟨⟨t,sched⟩,ready⟩ := good
  rw [Candidate.put,Packed.equivalent w n sched ready.sends]
  exact exact_bytes w n ready

theorem issued (good : x.Suitable ps) (width : legal w) (path : Meaning (limits w n) [] ps xs)
    (fits : Write.fits xs) (ctx : ContextTables) (dicts : Sources) :
    Stream ctx dicts false (x.put w xs.length) xs := by
  obtain ⟨⟨t,sched⟩,ready⟩ := good
  rw [Candidate.put,Packed.equivalent _ _ sched ready.sends]
  exact stream width path fits sched ready.sends ctx dicts

def prepare (src : Source w) (strategy : Pipeline w) (xs : Bytes) :=
  strategy.solve (phrases (src.tokens xs))

def compress (src : Source w) (strategy : Pipeline w) (xs : Bytes) : Option Bytes := do
  if Write.fits xs then
    let x ← prepare src strategy xs
    return x.put w xs.length
  else none

def adaptive (src : Source w) (strategy : Pipeline w) (xs : Bytes) :=
  if Write.fits xs then
    match prepare src strategy xs with
    | none => directStore xs
    | some y => if y.bytes w xs.length < storedSize xs.length then y.put w xs.length else directStore xs
  else directStore xs

theorem prepared (src : Source w) (strategy : Pipeline w) (width : legal w) (fits : Write.fits xs) :
    ∃ x, prepare src strategy xs = some x ∧ x.Suitable (phrases (src.tokens xs)) :=
  strategy.valid width _ (eligible (converted (src.valid xs)) fits.2)

theorem result (src : Source w) (strategy : Pipeline w) (width : legal w) (fits : Write.fits xs)
    (ctx : ContextTables) (dicts : Sources) :
    ∃ wire, compress src strategy xs = some wire ∧ Stream ctx dicts false wire xs ∧
      (adaptive src strategy xs).length = min wire.length (storedSize xs.length) := by
  obtain ⟨x,hit,ok⟩ := prepared src strategy width fits
  refine ⟨x.put w xs.length,by simp [compress,fits,hit],
    issued ok width (converted (src.valid xs)) fits _ _,?_⟩
  rw [adaptive,ite_eq_left fits,hit,size w xs.length ok]
  dsimp only
  split
  · rw [size w xs.length ok];omega
  · rw [direct_size];omega

theorem roundtrip (src : Source w) (strategy : Pipeline w) (width : legal w)
    (s : Standard) (room : xs.length ≤ n) :
    decompress s n (adaptive src strategy xs) = some xs := by
  have stored : decompress s n (directStore xs) = some xs := direct_roundtrip s room
  rw [adaptive]
  split
  next fits =>
    obtain ⟨x,hit,ok⟩ := prepared src strategy width fits
    rw [hit]
    dsimp only
    split
    · exact decode_iff.mpr ⟨room,issued ok width (converted (src.valid xs)) fits _ _⟩
    · exact stored
  next => exact stored

end RCompress.Brotli.Encode
