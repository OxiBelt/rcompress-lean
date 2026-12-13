import RCompress.Formats.Zstd.BlockScan
import RCompress.Formats.Zstd.RingDecode
import RCompress.Core.DriverPackets

namespace RCompress.Zstd.Incremental
open Wire LZ SplitReplay

structure Session where
  header : Header
  src : Sources
  tracks : Tracks
  ring : Ring
  position : Nat
  digest : XXH.State

inductive Mode where
  | frames (seen : Bool)
  | payload (active : Session)
  | check (expected : Nat)

structure State where
  left : Nat
  mode : Mode

def begin (p : Policy) (k : Nat) : Option Header → Option (State × Bytes)
  | none => some (⟨k,.frames true⟩,[])
  | some h => do
    if h.window ≤ p.maxWindow then
      let d ← chooseDictionary p h.dictionary
      let ss := Session.mk h (source p h d) d.tracks (Ring.create 0) 0 XXH.start
      some (⟨k,.payload ss⟩,[])
    else none

def close (h : Header) (position : Nat) (digest : XXH.State) : Option Mode :=
  if lengthOK h.content position then
    if h.checksum then some (.check (XXH.result digest).toUInt32.toNat)
    else some (.frames true)
  else none

def extend (enabled : Bool) (s : XXH.State) (xs : Bytes) :=
  if enabled then XXH.feed s xs else XXH.start

def advance (ss : Session) (last : Bool) (ys : Array UInt8) (t : Tracks) : Option Mode :=
  let size := ss.position + ys.size
  let hash := extend ss.header.checksum ss.digest ys.toList
  if last then close ss.header size hash
  else some (.payload ⟨ss.header,ss.src,t,ss.ring.bulk ss.src.ceiling ys,size,hash⟩)

def produce (k : Nat) (ss : Session) (b : Block) : Option (State × Bytes) := do
  let (ys,t) ← buffered ss.src ss.tracks ss.ring ss.position k b
  if ys.size ≤ min k 131072 then
    let next ← advance ss b.last ys t
    some (⟨k-ys.size,next⟩,ys.toList)
  else none

def verify (k expected actual : Nat) : Option (State × Bytes) :=
  if actual = expected then some (⟨k,.frames true⟩,[]) else none

abbrev Phase := Start ⊕ BlockState ⊕ Octets

def scanner (p : Policy) (k : Nat) : Mode → Scanner Phase (State × Bytes)
  | .frames _ => (opening.filterMap (begin p k)).onLeft
  | .payload ss => ((block ss.header.window).filterMap (produce k ss)).onLeft.onRight
  | .check expected => (trailer.filterMap (verify k expected)).onRight.onRight

def machine (p : Policy) : Driver State Phase where
  reader s := scanner p s.left s.mode
  active s := by cases s.mode <;> exact ⟨_,rfl⟩
  done s := match s.mode with
    | .frames seen => seen
    | _ => false

def initial (k : Nat) : Driver.Cursor State Phase := .fresh ⟨k,.frames false⟩
def packet (p : Policy) := (machine p).packet
def pull (p : Policy) := (machine p).pull

def consume (p : Policy) (k : Nat) (m : Mode) := (machine p).consume ⟨k,m⟩

def file (p : Policy) (k : Nat) (packets : List Bytes) :=
  (machine p).packets (initial k) packets

theorem partition (p : Policy) (k : Nat) (packets : List Bytes) :
    file p k packets = consume p k (.frames false) packets.flatten :=
  Driver.packets_eq ..

end RCompress.Zstd.Incremental
