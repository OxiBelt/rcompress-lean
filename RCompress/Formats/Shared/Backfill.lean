import RCompress.Spec.PullSchedule
import RCompress.Formats.Shared.Split
import RCompress.Formats.Brotli.Store

namespace RCompress.Brotli.Rolling.Link
open RCompress Wire LZ Shared

def written (h : History) (dict : Buffer) (d j n : Nat) : History :=
  ⟨fromDictionary dict h.bytes d j n,h.recent.record (One.tag d) d⟩

theorem entry (e : Environment) (h : History) {d j n : Nat}
    (start : 0 < j) (fit : j ≤ e.sources.lz.size)
    (whenAt : d = min e.window h.bytes.size+j) (upper : d ≤ 67108860)
    (lo : 2 ≤ n) (hi : n ≤ 16777216) :
    Split.Step e h d n (written h e.sources.lz d j n) := by
  have action :
      copy e h (Split.link e h d n) n = some (written h e.sources.lz d j n) := by
    have outer : d ≤ h.available e.window+e.sources.lz.size := by unfold History.available;omega
    have past : ¬d ≤ h.available e.window := by unfold History.available;omega
    have delta : d-h.available e.window = j := by unfold History.available;omega
    have nz : d ≠ 0 := by omega
    simp [copy,Split.link,written,nz,outer,past,delta]
  refine ⟨by omega,upper,lo,hi,(copy_sound action).1,?_⟩
  have len := congrArg List.length (dictionary_replay e.sources.lz h.bytes d j n)
  simp only [List.length_append,head_size _ fit,Array.length_toList,scalar_length] at len
  simp only [written];omega

def dist (w : Window) (xs : Bytes) (j : Nat) := min w.size xs.length + j
def bits (w : Window) (xs : Bytes) (j n : Nat) :=
  pack (w.wire ++ (rawBlock w.wire.length xs ++ Split.single true (dist w xs j) n))

def result (w : Window) (dict : Buffer) (xs : Bytes) (j n : Nat) :=
  xs ++ periodic (fullView dict w.size xs) (dist w xs j) n

theorem valid (ctx : ContextTables) (src : Sources) (w : Window)
    (windowOK : w.Valid true) (base : w.large = false)
    {xs : Bytes} {j n : Nat} (pos : 0 < xs.length) (small : xs.length ≤ 65536)
    (start : 0 < j) (fit : j ≤ src.lz.size) (upper : dist w xs j ≤ 67108860)
    (lo : 2 ≤ n) (hi : n ≤ 16777216) :
    Stream ctx src true (bits w xs j n) (result w src.lz xs j n) := by
  have read := window_read windowOK []
  rw [List.append_nil] at read
  let e := environment ctx src w
  have first := raw_valid e {} w.wire.length pos small
  have incoming : (History.put {} xs).bytes = xs.toArray := by simp [History.put]
  have next := entry e (History.put {} xs) start fit
    (show dist w xs j = min e.window (History.put {} xs).bytes.size + j by
      rw [incoming, List.size_toArray];rfl) upper lo hi
  refine ⟨_,_,_,_,accept_of_run read,.more first (.last (next.block base true _)),?_,unpack_pack _⟩
  rw [written,result,incoming]
  exact (equivalent fit (w := w.size) (h := xs) (d := dist w xs j) rfl
    (by unfold dist;omega) n).symm

theorem roundTrip (ctx : ContextTables) (src : Sources) (w : Window)
    (windowOK : w.Valid true) (base : w.large = false)
    {xs : Bytes} {j n : Nat} (pos : 0 < xs.length) (small : xs.length ≤ 65536)
    (start : 0 < j) (fit : j ≤ src.lz.size) (upper : dist w xs j ≤ 67108860)
    (lo : 2 ≤ n) (hi : n ≤ 16777216) :
    decode ctx src true (xs.length+n) (bits w xs j n) = some (result w src.lz xs j n) :=
  decode_iff.mpr ⟨by simp [result],valid ctx src w windowOK base pos small start fit upper lo hi⟩

end RCompress.Brotli.Rolling.Link
