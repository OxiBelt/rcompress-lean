import RCompress.Formats.Deflate.MemberSeries
import RCompress.Formats.Deflate.FlagCut

namespace RCompress.Deflate.Collect
open Wire Splice

variable {f : Entry} {fs : List Entry} {x raw : Bytes}

theorem Entry.Meaning.lower (ok : f.Meaning x) : 2 ≤ f.raw.length := by
  obtain ⟨_,_,a,_⟩ := ok
  have spot := Patch.located a
  have size := congrArg List.length spot.original
  obtain ⟨⟨_,_,shape,_⟩⟩ := a
  obtain ⟨pre,tail,_,eq,_,le⟩ := Patch.split 0 shape.tokens shape.nonempty
  rw [unpack_length,List.length_append,eq,List.length_append,List.length_cons] at size
  omega

theorem Series.ceiling (ok : Series fs x raw) : 20*fs.length ≤ raw.length := by
  induction ok with
  | empty => simp
  | cons first _ ih =>
    have := first.size
    have := first.payload.lower
    rw [List.length_cons,List.length_append];omega

def smallest := Gzip.wrap {} [] (pack (fixedBlock true []))

theorem sharp : Gzip.Member [] smallest ∧ smallest.length = 20 := by
  have ready := fixed_block (LZ.Expands.nil (p := limits) []) .complete true 0
  refine ⟨Gzip.wrap_spec Gzip.default_valid (StreamBits.last ready).pack,?_⟩
  simp only [smallest,Gzip.wrap,List.length_append,little_length,pack_length,
    show ({} : Gzip.Header).bytes.length = 10 from by decide +kernel]
  decide +kernel

theorem repeated (n : Nat) :
    let input := (List.replicate n smallest).flatten
    Gzip.Many [] input ∧ input.length = 20*n ∧
    ∃ fs, Series fs [] input ∧ fs.length = n := by
  obtain ⟨f,ok⟩ := recover sharp.1
  induction n with
  | zero => exact ⟨.nil,rfl,[],.empty,rfl⟩
  | succ n ih =>
    obtain ⟨_,len,fs,parts,count⟩ := ih
    have next := Series.cons ok parts
    simp only [List.replicate_succ,List.flatten_cons]
    exact ⟨next.input,by rw [List.length_append,len,sharp.2,Nat.mul_succ,Nat.add_comm],
      _,next,by rw [List.length_cons,count]⟩

end RCompress.Deflate.Collect
