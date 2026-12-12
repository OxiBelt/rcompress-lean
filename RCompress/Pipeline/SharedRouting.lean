import RCompress.Algorithms.SharedIndex
import RCompress.Formats.Shared.Stream

namespace RCompress.Shared.Routing
open Brotli Wire

/-- An immutable index may be shared by many streams. The environment
    supplies the window and tables selected by the stream header. -/
structure Prepared where
  sources : Sources
  index : Index
  valid : sources.staticLists.length ≤ 64
  built : index = build sources.staticLists

def prepare (s : Sources) (ok : s.staticLists.length ≤ 64) : Prepared := ⟨s,build s.staticLists,ok,rfl⟩

def Prepared.decode (p : Prepared) (ctx : ContextTables) (large : Bool)
    (limit : Nat) (input : Bytes) :=
  decodeWith (issue p.index) ctx p.sources large limit input

theorem Prepared.eq (p : Prepared) (ctx : ContextTables) (large : Bool)
    (limit : Nat) (input : Bytes) :
    p.decode ctx large limit input = Brotli.decode ctx p.sources large limit input := by
  have independent (w : Window) :
      issue p.index (environment ctx p.sources w) = Brotli.issue (environment ctx p.sources w) := by
    rw [p.built]
    exact issue_eq p.valid
  simp only [Prepared.decode,Brotli.decode,decodeWith,independent]

theorem Prepared.exact (p : Prepared) (ctx : ContextTables) (large : Bool)
    (limit : Nat) (input out : Bytes) :
    p.decode ctx large limit input = some out ↔
    out.length ≤ limit ∧ Stream ctx p.sources large input out := by
  rw [p.eq,decode_iff]

def decoder (ctx : ContextTables) (src : Sources) (large : Bool) : Nat → Bytes → Option Bytes :=
  if ok : src.staticLists.length ≤ 64 then
    (prepare src ok).decode ctx large
  else Brotli.decode ctx src large

theorem decoder_eq (ctx : ContextTables) (src : Sources) (large : Bool) :
    decoder ctx src large = Brotli.decode ctx src large := by
  funext k xs
  unfold decoder
  split
  next ok => exact (prepare src ok).eq ctx large k xs
  next => rfl

def inflate (s : Standard) (d : Shared.File) :=
  decoder s.context (d.compile s) true

theorem inflate_eq (s : Standard) (d : Shared.File) :
    inflate s d = Shared.inflate s d := decoder_eq ..

end RCompress.Shared.Routing
