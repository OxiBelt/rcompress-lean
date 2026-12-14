import RCompress.Formats.Brotli.WindowFloor
import RCompress.Formats.Brotli.TrackedSequence
import RCompress.Core.RephaseEdit

namespace RCompress.Brotli.Resize
open Wire

structure Profile where
  original : Window
  demand : Nat
  leading : Nat
  deriving Repr, DecidableEq, BEq

/-- A body witness connects the original wire, command addresses
    and first byte alignment to the three scalar profile fields. -/
def Certified (t : ContextTables) (d : Sources) (shared : Bool) (xs out : Bytes)
    (p : Profile) :=
  p.original.Valid shared ∧ ∃ h bs ss mark,
    Tracked (environment t d p.original) p.original.wire.length {} h bs ss mark ∧
    out = h.bytes.toList ∧ xs = pack (p.original.wire ++ bs) ∧
    p.demand = bound ss ∧ p.leading = FirstPad.split mark bs

def Profile.Allows (p : Profile) (shared : Bool) (w : Window) :=
  w.Valid shared ∧ w.large = p.original.large ∧
    min p.original.size p.demand = min w.size p.demand

def Profile.patch (p : Profile) (xs : Bytes) (w : Window) (lanes : Nat) :=
  FirstPad.advise xs.toArray p.original.wire.length p.leading w.wire lanes

def Profile.price (p : Profile) (bytes : Nat) (w : Window) :=
  FirstPad.extent w.wire.length p.leading + (bytes-FirstPad.extent p.original.wire.length p.leading)

variable {t : ContextTables} {d : Sources} {shared : Bool} {xs out : Bytes}
  {p : Profile} {w : Window}

theorem header (ok : w.Valid shared) : (window shared).accepts w w.wire := by
  obtain ⟨_,valid,eq⟩ := (Grammar.run_iff ..).mp (window_read ok [])
  rw [List.append_nil,List.append_nil] at eq
  rwa [eq]

theorem Certified.initial (proof : Certified t d shared xs out p) :
    Stream t d shared xs out := by
  obtain ⟨win,h,body,sites,cut,run,eq,rfl,_,_⟩ := proof
  exact ⟨_,_,_,_,header win,run.erase,eq,unpack_pack _⟩

theorem Certified.legal (proof : Certified t d shared xs out p) :
    p.Allows shared p.original ∧ p.demand ≤ out.length := by
  obtain ⟨win,h,body,sites,cut,run,rfl,rfl,peak,mark⟩ := proof
  exact ⟨⟨win,rfl,rfl⟩,by rw [peak,Array.length_toList]; exact run.bounded⟩

theorem Certified.correct (proof : Certified t d shared xs out p)
    (ok : p.Allows shared w) (lanes : Nat) :
    let result := (p.patch xs w lanes).apply xs.toArray
    Stream t d shared result out ∧ result.length = p.price xs.length w := by
  obtain ⟨_,h,body,sites,cut,run,eq,rfl,peak,mark⟩ := proof
  obtain ⟨valid,mode,same⟩ := ok
  rw [peak] at same
  have stable : Stable d.lz.size p.original.size w.size sites := characterize.mpr same
  have new := run.transfer stable w.wire.length
  have change : resize (environment t d p.original) w.size = environment t d w := by
    simp [resize,environment,mode]
  rw [change] at new
  have fit := run.fit
  simp only [Profile.patch,Profile.price,mark,FirstPad.emit,FirstPad.result fit]
  exact ⟨⟨_,_,_,_,header valid,new,eq,unpack_pack _⟩,FirstPad.price fit w.wire⟩

theorem Certified.minimal (proof : Certified t d shared xs out p) :
    p.Allows shared (lower p.original p.demand) ∧
      ∀ w, p.Allows shared w → (lower p.original p.demand).bits ≤ w.bits := by
  obtain ⟨yes,_,_,ss,_,_,_,_,peak,_⟩ := proof
  obtain ⟨stable,opt⟩ := smallest yes d.lz.size ss
  rw [peak]
  refine ⟨⟨(valid yes _).1,rfl,by rw [peak];exact characterize.mp stable⟩,?_⟩
  intro w allowed
  have same := allowed.2.2
  rw [peak] at same
  exact opt w allowed.1 (characterize.mpr same)

end RCompress.Brotli.Resize
