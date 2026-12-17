import RCompress.Formats.Brotli.Segmentation.PreparedCopy

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

/-- Prepared once per source set. The resolver closes over completed pages. -/
structure Installed where
  src : Sources
  fetch : Resolver

namespace Installed

@[noinline] def make (m : Layout) (limit : Nat) (s : Sources) : Installed :=
  let ps := Shelf.prepare m limit s
  ⟨s,Shelf.read m ps s.contexts⟩

def inflate (p : Installed) (ctx : ContextTables) (shared : Bool) :=
  decodeWith (Resolver.command p.fetch) ctx p.src shared

def plain (m : Layout) (limit : Nat) (s : Standard) :=
  (make m limit (ordinary s)).inflate s.context false

def parse (m : Layout) (limit : Nat) (s : Standard) (large : Bool) (dict : Bytes) :
    Option Installed := do
  let f ← Shared.File.read large dict
  return make m limit (f.compile s)

def shared (m : Layout) (limit : Nat) (s : Standard) (large : Bool)
    (dict : Bytes) (k : Nat) (xs : Bytes) := do
  let p ← parse m limit s large dict
  p.inflate s.context true k xs

theorem lawful (p : Installed) (ok : Faithful p.src p.fetch)
    (ctx : ContextTables) (ext : Bool) :
    inflate p ctx ext = Brotli.decode ctx p.src ext := by
  have step (w : Window) : Resolver.command p.fetch (environment ctx p.src w) =
      issue (environment ctx p.src w) := Resolver.commandEq ok
  funext k xs
  simp only [inflate,Brotli.decode,decodeWith,step]

theorem refinement (m : Layout) (limit : Nat) (s : Sources) (ctx : ContextTables) (ext : Bool) :
    inflate (make m limit s) ctx ext = Brotli.decode ctx s ext :=
  lawful _ (shelfFaithful m limit s) _ _

theorem plainEq (m : Layout) (limit : Nat) (s : Standard) :
    plain m limit s = Brotli.decompress s :=
  refinement m limit (ordinary s) s.context false

theorem sharedEq (m : Layout) (limit : Nat) : shared m limit = Shared.decompress := by
  funext s large dict k xs
  simp only [shared,parse,Shared.decompress,Shared.inflate,Option.bind_eq_bind,Option.bind_assoc,
    Option.pure_def,Option.bind_some,refinement]

theorem plainSpec {s : Standard} {k : Nat} {xs out : Bytes} (m : Layout) (limit : Nat) :
    plain m limit s k xs = some out ↔
      out.length ≤ k ∧ Stream s.context (ordinary s) false xs out := by
  rw [plainEq,Brotli.decompress,decode_iff]

theorem sharedSpec {s : Standard} {k : Nat} {xs out dict : Bytes} {large : Bool}
    (m : Layout) (limit : Nat) :
    shared m limit s large dict k xs = some out ↔
      out.length ≤ k ∧ Shared.Represents s large dict xs out := by
  rw [sharedEq,Shared.decompress_iff]

end Installed

end Tile

end RCompress.Brotli.Segment
