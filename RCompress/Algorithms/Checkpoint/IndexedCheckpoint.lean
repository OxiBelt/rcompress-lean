import RCompress.Algorithms.Checkpoint.SparseDiscovery
import RCompress.Algorithms.Checkpoint.SparseCheckpoint

namespace RCompress.LZ.Checkpoint
open Credit

def route (n r : Nat) (s : Credit.Span) (ts : List Token) :=
  let k := min n (r-s.size)
  List.range k ++ outside s ts k

def readKey (a : Array UInt8) (r : Nat) (s : Credit.Span) (ts : List Token) :=
  (route a.size r s ts).map (fun j => a[a.size-1-j]?.getD 0)

def capture (a : Array UInt8) (r : Nat) (ts : List Token) :=
  readKey a r (Credit.bill ts) ts

variable {p : Limits} {a : Array UInt8} {h x : Bytes} {ts : List Token}

theorem routeEq (ok : Expands p h ts x) (n r : Nat) :
    route n r (Credit.bill ts) ts = addresses n r ts := by
  unfold route
  dsimp only
  rw [outsideEq ok]
  rfl

theorem captureEq (ok : Expands p a.toList ts x) (r : Nat) :
    capture a r ts = key a.size r ts a.toList := by
  rw [capture,readKey,routeEq ok,key,collect]
  apply List.map_congr_left
  intro j mem
  have le := (possible.mp ⟨_,ok⟩).2.1
  rw [Array.length_toList] at le
  have bound := limit mem
  unfold span at bound
  rw [List.getElem?_toArray (xs := a.toList.reverse),List.getElem?_reverse (by rw [Array.length_toList];omega),
    Array.length_toList,Array.getElem?_toList]

theorem readRestore (ok : Expands p a.toList ts x) (r : Nat) :
    observe p r (rebuild a.size r ts (capture a r ts)) ts =
      some (x,retain r (a.toList++x)) := by
  rw [captureEq ok]
  simpa only [Array.length_toList] using restore ok r

end RCompress.LZ.Checkpoint
