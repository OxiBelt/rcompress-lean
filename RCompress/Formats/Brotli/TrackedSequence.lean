import RCompress.Formats.Brotli.TrackedMeta

namespace RCompress.Brotli.Resize
open Wire FirstPad

inductive Tracked (e : Environment) :
    Nat → History → History → Bits → List Site → Option Nat → Prop where
  | last {p h out bits ss cut} :
    Piece e p h true out bits ss cut → Tracked e p h out bits ss cut
  | more {p h mid out a b xs ys c d} :
    Piece e p h false mid a xs c → Tracked e (p+a.length) mid out b ys d →
    Tracked e p h out (a++b) (xs++ys) (connect c a.length d)

variable {e : Environment} {p w : Nat} {h out : History} {body : Bits}
  {ss : List Site} {mark : Option Nat}

theorem Tracked.erase (seen : Tracked e p h out body ss mark) :
    Sequence e p h out body := by
  induction seen with
  | last item => exact .last item.erase
  | more item _ ih => exact .more item.erase ih

theorem Tracked.fit (seen : Tracked e p h out body ss mark) :
    Fits p body mark := by
  induction seen with
  | last item => exact item.fit
  | more item _ ih => exact fits_connect item.fit ih

theorem Tracked.transfer (seen : Tracked e p h out body ss mark)
    (stable : Stable e.sources.lz.size e.window w ss) (q : Nat) :
    Sequence (resize e w) q h out (adjust p q mark body) := by
  induction seen generalizing q with
  | last item => exact .last (item.move stable q)
  | more item later ih =>
    rw [Stable,List.forall_mem_append] at stable
    rw [transport item.fit later.fit]
    exact .more (item.move stable.1 _) (ih stable.2 _)

theorem Piece.bounded {last} (item : Piece e p h last out body ss mark) :
    bound ss ≤ out.bytes.size := by
  cases item with
  | @block header _ _ _ _ tag content =>
    generalize header.kind = kind at content
    cases content with
    | empty | skip | literals => exact Nat.zero_le _
    | commands ok =>
      obtain ⟨_,_,_,_,_,cmd,_⟩ := ok
      exact cmd.bounded

theorem Tracked.bounded (seen : Tracked e p h out body ss mark) :
    bound ss ≤ out.bytes.size := by
  induction seen with
  | last item => exact item.bounded
  | more item later ih =>
    rw [append]
    exact Nat.max_le.mpr ⟨Nat.le_trans item.bounded later.erase.grows,ih⟩

end RCompress.Brotli.Resize
