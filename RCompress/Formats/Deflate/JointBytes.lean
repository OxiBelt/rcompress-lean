import RCompress.Formats.Deflate.JointBits
import RCompress.Algorithms.Waves.PriceProjection

namespace RCompress.Deflate.JointFixed
open LZ LZ.Wave Joint

def stored (x : Flat.Entry) : Price := ((x.price.1+7)/8,x.price.2)

def BytePrice (r : Request) (q : Price) :=
  ∃ bytes ts b, Physical r bytes ts b q.2 ∧ bytes.length = q.1

def blocks (r : Request) (m : Method) := Project.prune stored (r.solutions m)

variable {r : Request} {q : Price} {m : Method} {x : Flat.Entry}

theorem selected (hit : x ∈ blocks r m) : x ∈ r.solutions m :=
  ((Project.order stored).basic _).valid _ hit

theorem actual (wide : 0 < r.width) (hit : x ∈ r.solutions m) :
    BytePrice r (stored x) :=
  ⟨_,_,_,realized wide hit,Request.wire_size wide hit⟩

theorem below (wide : 0 < r.width) (deep : r.work.Full) (m : Method)
    (q : Price) (legal : BytePrice r q) :
    ∃ x ∈ r.solutions m, Under (stored x) q := by
  obtain ⟨bytes,ts,b,ok,eq⟩ := legal
  obtain ⟨x,hit,low,small⟩ := covers wide deep ok m
  have size := ok.1.size.2
  exact ⟨_,hit,show (x.price.1+7)/8 ≤ q.1 by omega,small⟩

theorem byte_frontier (wide : 0 < r.width) (deep : r.work.Full) :
    q ∈ (blocks r m).map stored ↔ Project.Minimal (BytePrice r) q :=
  Project.exact stored (fun _ hit => actual wide hit) (below wide deep m)

end RCompress.Deflate.JointFixed

namespace RCompress.Deflate.JointFixed
open LZ LZ.Wave Joint

variable {r : Request} {m : Method} {bytes : Bytes}

theorem bytes_le (wide : 0 < r.width) (deep : r.work.Full) (full : r.work.cap = 32768)
    (valid : FixedStream r.history r.source bytes) (m : Method) :
    ∃ x ∈ blocks r m, (write x).length ≤ bytes.length := by
  obtain ⟨ts,b,spell⟩ := grammar.mp valid
  obtain ⟨k,ok⟩ := any wide full spell
  have price : BytePrice r (bytes.length,k) := ⟨_,_,_,ok,rfl⟩
  obtain ⟨x,hit,low⟩ := Project.covers stored (below wide deep m) price
  exact ⟨x,hit,by rw [Request.wire_size wide (selected hit)];exact low.1⟩

theorem optimal_length (wide : 0 < r.width) (deep : r.work.Full)
    (full : r.work.cap = 32768) (m : Method) :
    ((blocks r m).map (fun x => (write x).length)).min? =
      some (optimalFixed r.history r.source).length := by
  have valid : FixedStream r.history r.source (optimalFixed r.history r.source) :=
    serializeFixed_valid (LZ.best_valid ..)
  obtain ⟨x,hit,le⟩ := bytes_le wide deep full valid m
  have bound (y : Flat.Entry) (mem : y ∈ blocks r m) :
      (optimalFixed r.history r.source).length ≤ (write y).length :=
    optimalFixed_min (grammar.mpr ⟨_,_,Request.spelling wide (selected mem)⟩)
  rw [List.min?_eq_some_iff]
  refine ⟨List.mem_map.mpr ⟨x,hit,Nat.le_antisymm le (bound x hit)⟩,?_⟩
  intro n h
  obtain ⟨z,mem,rfl⟩ := List.mem_map.mp h
  exact bound z mem

end RCompress.Deflate.JointFixed
