import RCompress.Formats.Zlib.Preset.CompiledGroup

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

def request (m : Header) (k : Nat) (body : Bytes) : Query := ⟨m,body.length-4,k⟩

variable {m : Header} {d e body : Bytes} {k i : Nat} {xs : List Bytes}

theorem accepted (ok : m.Valid) (on : m.preset) (eq : Adler.digest d = Adler.digest e)
    (same : (request m k body).Agrees d e) :
    cached m.window k body (freeze d) = cached m.window k body (freeze e) := by
  rw [original ok on,original ok on,eq]
  exact same (big 4 (Adler.digest e) ++ body) (by simp [request];omega)

theorem one {α : Type} {f : α → Option Bytes} {x : α} {ys : List α} (mem : x ∈ ys)
    (same : ∀ y ∈ ys, f x = f y) : solve f ys = Answer.absent.add (f x) := by
  apply Answer.unique (solution ..)
  apply Answer.congruent (Answer.extend Answer.initial (f x))
  intro result
  rw [Possible]
  constructor
  · rintro (bad|hit)
    · contradiction
    · exact ⟨x,mem,hit⟩
  · rintro ⟨y,hy,got⟩
    exact .inr ((same y hy).trans got)

theorem solo (ok : m.Valid) (on : m.preset)
    (uniform : ∀ y ∈ d::xs, Adler.digest y = i)
    (yes : (request m k body).demand ≤ (join (freeze d) (frozen xs)).code) :
    evaluate m k body (frozen (d::xs)) =
      Answer.absent.add (cached m.window k body (freeze d)) := by
  have q : (request m k body).Valid := ⟨ok,on⟩
  have agree := (answer d xs q).mp yes
  refine one (x := freeze d) (by simp [frozen]) ?_
  intro y hit
  obtain ⟨z,h,rfl⟩ := List.mem_map.mp hit
  exact accepted ok on ((uniform d List.mem_cons_self).trans (uniform z h).symm)
    (agree d List.mem_cons_self z h)

end Catalogue

end RCompress.Zlib.Preset
