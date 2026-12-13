import RCompress.Formats.Integrity
import RCompress.Formats.Zlib.ZlibCodes

namespace RCompress.Zlib.Incremental
open Wire Opening Envelope

def wrap {σ : Type} (reader : Scanner σ Settings) (d : Option Bytes) :
    Wrapper σ Settings Adler.Pair where
  header := reader
  params s := {window := s.window}
  history s := s.history d
  integrity := adler

def wrapper (d : Option Bytes) :=
  wrap (Direct.fast .split (d.map fun b => big 4 (Adler.checksum b))) d

def bare := wrap Direct.Bare.scanner none

variable {σ : Type} {p : Scanner σ Settings} {d : Option Bytes}
  {k n : Nat} {out xs tail : Bytes}

theorem header (d : Option Bytes) : (wrapper d).header.read = (Opening.scanner d).read := by
  unfold wrapper
  rw [Direct.fast_eq];exact Direct.same d

theorem stream_iff (same : p.read = (Opening.scanner d).read) :
    (wrap p d).read k xs = some (out,n,tail) ↔
      n = k-out.length ∧ Zlib.read d k xs = some (out,tail) := by
  rw [Wrapper.exact,Zlib.read_iff]
  simp only [wrap,same,adler_eq]
  constructor
  · rintro ⟨room,rfl,param,rest,raw,seen,body,rfl⟩
    obtain ⟨h,seed,valid,rfl,known,rfl⟩ := Opening.exact.mp seen
    rw [window_eq valid] at body
    refine ⟨rfl,room,_,.data valid known body
      (beField_iff.mpr ⟨Adler.digest_bound out,rfl⟩),?_⟩
    simp only [List.append_assoc]
  · rintro ⟨rfl,room,front,spec,rfl⟩
    cases spec with
    | @data h seed history payload sum valid preset body digest =>
      obtain ⟨_,rfl⟩ := beField_iff.mp digest
      have known : (settings h).history d = history := Opening.chosen preset rfl
      refine ⟨room,rfl,settings h,payload++big 4 (Adler.digest out)++tail,payload,?_,?_,rfl⟩
      · exact Opening.exact.mpr ⟨h,seed,valid,rfl,by rwa [known],by simp only [List.append_assoc]⟩
      · rw [window_eq valid,known];exact body

theorem result {chunks : List Bytes} :
    ((wrapper d).run k chunks).extract = some (out,n,tail) ↔
    n = k-out.length ∧ Zlib.read d k chunks.flatten = some (out,tail) := by
  rw [Wrapper.composed]
  exact stream_iff (header d)

theorem bare_result {chunks : List Bytes} :
    (bare.run k chunks).extract = some (out,n,tail) ↔
    n = k-out.length ∧ Zlib.read none k chunks.flatten = some (out,tail) := by
  rw [Wrapper.composed]
  exact stream_iff Direct.Bare.equally

def decode (d : Option Bytes) (k : Nat) (chunks : List Bytes) : Option Bytes := do
  let (out,_,tail) ← ((wrapper d).run k chunks).extract
  if tail = [] then some out else none

theorem identical (d : Option Bytes) (k : Nat) (chunks : List Bytes) :
    decode d k chunks = Zlib.decode d k chunks.flatten := by
  apply Option.ext
  intro out
  simp only [decode,Zlib.decode,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    result]
  constructor
  · rintro ⟨x,n,r,⟨_,h⟩,ok⟩;exact ⟨x,r,h,ok⟩
  · rintro ⟨x,r,h,ok⟩;exact ⟨x,_,r,⟨rfl,h⟩,ok⟩

end RCompress.Zlib.Incremental
