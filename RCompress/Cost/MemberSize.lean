import RCompress.Formats.Gzip.GzipStream

namespace RCompress.Deflate
open Wire LZ

theorem first_min {r : Dynamic.Rule} {p w : Nat} {last : Bool} {h a : Bytes} {bs : Bits}
    (b : Block r w p h last a bs) : 10 ≤ bs.length := by
  cases b with
  | stored s =>
    cases s with
    | block _ x y _ =>
      simp only [List.length_cons,List.length_append,x.1,y.1];omega
  | fixed body =>
    obtain ⟨ts,spec,_⟩ := body
    obtain ⟨_,rfl⟩ := body_encoding.mp spec
    simp only [List.length_cons,fixed_body_length ts 1];omega
  | dynamic spec _ =>
    have := spec.bound.1
    simp only [List.length_append,List.length_cons];omega

theorem stream_min {r : Dynamic.Rule} {w : Nat} {h a xs : Bytes} (x : Stream r w h a xs) :
    2 ≤ xs.length := by
  obtain ⟨data,pad,spec,_,eq⟩ := x
  have len := congrArg List.length eq
  rw [unpack_length,List.length_append] at len
  cases spec with
  | last b => have := first_min b;omega
  | cons b _ => have := first_min b;rw [List.length_append] at len;omega

end RCompress.Deflate

namespace RCompress.Gzip
open Wire

theorem Member.bound {xs out : Bytes} (ok : Member out xs) : 20 ≤ xs.length := by
  cases ok with
  | @data hdr _ _ _ _ h compressed c n =>
    obtain ⟨_,rfl⟩ := header_shape.mp h
    have := header_min hdr
    have := Deflate.stream_min compressed
    simp only [List.length_append,c.1,n.1];omega

def smallest := wrap {} [] (Deflate.serializeFixed [])

theorem attained : Member [] smallest ∧ smallest.length = 20 := by
  refine ⟨wrap_spec default_valid (raw := Deflate.serializeFixed []) ?_,?_⟩
  · have v : Deflate.Block .complete 32768 0 [] true [] (Deflate.fixedBlock true []) :=
      Deflate.fixed_block (LZ.Expands.nil _) _ _ _
    exact (Deflate.StreamBits.last v).pack
  · decide +kernel

theorem Many.short {xs out : Bytes} {k fuel : Nat} (ok : Many out xs) (bound : out.length ≤ k)
    (enough : xs.length / 20 ≤ fuel) : readMany k fuel xs = some out := by
  induction ok generalizing k fuel with
  | nil => cases fuel <;> simp [readMany]
  | @cons x y a b first _ ih =>
    have size := first.bound
    rw [List.length_append] at enough bound
    cases fuel with
    | zero => omega
    | succ n =>
      have step := (member_iff (xs := a ++ b) (rest := b) (k := k)).mpr ⟨by omega,_,first,rfl⟩
      have tail := ih (k := k-x.length) (fuel := n) (by omega) (by omega)
      have ne : a ++ b ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_append];omega)
      simp only [readMany,ne,↓reduceIte,step,Option.bind_eq_bind,Option.bind_some,tail,Option.pure_def]

end RCompress.Gzip
