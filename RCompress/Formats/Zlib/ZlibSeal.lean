import RCompress.Algorithms.AdlerReset
import RCompress.Formats.Gzip.SymbolicCopy
import RCompress.Formats.Zlib

namespace RCompress.Zlib.Symbolic
open Wire LZ

def collect (h : Bytes) (d n : Nat) :=
  let cut := h.length-d
  let r := n%d
  let tail := h.drop cut
  let p := Adler.run Adler.start (h.take cut)
  let y := Adler.run p (tail.take r)
  let s := Adler.run y (tail.drop r)
  (s,Adler.quick false d n p s y)

variable {h wire : Bytes} {d n : Nat}

theorem result (pos : 0 < d) (fit : d ≤ h.length) (n : Nat) :
    collect h d n =
      (Adler.run Adler.start h,Adler.run Adler.start (Gzip.Symbolic.target h d n)) := by
  have sem := (Adler.verified false).interval
    (periodic_spec (n := n) pos fit) (Nat.le_refl _)
  have eq : (periodic h d n).take n = periodic h d n := by
    exact List.take_of_length_le (by simp)
  simp only [periodic_length,eq,List.take_add,Adler.emitter] at sem
  simp only [collect,← Adler.run_append,List.append_assoc,List.take_append_drop]
  exact congrArg (fun s => (Adler.run Adler.start h,s)) sem

def field (x : Adler.Pair) := big 4 (Adler.value x)

def plain (h : Bytes) (d n : Nat) :=
  (Header.make 1 false).bytes ++ Gzip.Symbolic.raw h d n ++ field (collect h d n).2

def code (d n : Nat) := pack (Deflate.fixedBlock true [.copy d n])

def preset (h : Bytes) (d n : Nat) :=
  let (s,z) := collect h d n
  (Header.make 1 true).bytes ++ field s ++ code d n ++ field (Adler.reset s z n)

theorem noSeed (short : h.length ≤ 65535) (pos : 0 < d) (fit : d ≤ h.length)
    (distance : d ≤ 32768) (lo : 3 ≤ n) (hi : n ≤ 258) :
    Stream none (Gzip.Symbolic.target h d n) (plain h d n) := by
  have ok := wrap_valid (supplied := none) 1 (Gzip.Symbolic.stream short pos fit distance lo hi)
  simp only [wrap,dictID,List.append_nil,Adler.checksum_eq] at ok
  rw [plain,result pos fit];exact ok

theorem useSeed (pos : 0 < d) (fit : d ≤ h.length)
    (distance : d ≤ 32768) (lo : 3 ≤ n) (hi : n ≤ 258) :
    Stream (some h) (periodic h d n) (preset h d n) := by
  have one : Step Deflate.limits h (.copy d n) (periodic h d n) :=
    ⟨⟨distance,by omega,lo,hi⟩,periodic_length,periodic_spec pos fit⟩
  have ok : Expands Deflate.limits h [.copy d n] (periodic h d n) := by
    simpa only [List.append_nil] using Expands.cons one (Expands.nil _)
  have payload := (Deflate.StreamBits.last (Deflate.fixed_block ok .complete true 0)).pack
  have valid := wrap_valid (supplied := some h) 1 payload
  have e := Adler.restore h (periodic h d n)
  rw [periodic_length] at e
  simp only [preset,result pos fit,Gzip.Symbolic.target,e,field]
  simp only [wrap,dictID,Adler.checksum_eq] at valid
  exact valid

end RCompress.Zlib.Symbolic
