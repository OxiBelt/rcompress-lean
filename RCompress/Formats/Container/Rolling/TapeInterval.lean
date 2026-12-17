import RCompress.Formats.Container.Rolling.SpillInterval

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire

/-- Read just the specified interval of the occupied ring plus
    private output. Never flatten the accessible source. -/
def fetch (t : LZ.Tape) (size lo hi : Nat) : Bytes :=
  List.ofFn fun i : Fin (min hi size-lo) => t.back (size-(lo+i.val))

theorem exactFetch {t : LZ.Tape} {cap : Nat} {xs : Bytes}
    (ok : t.Holds cap xs) {lo : Nat} (inside : xs.length-t.available ≤ lo) (hi : Nat) :
    fetch t xs.length lo hi = portion xs lo hi := by
  apply List.ext_getElem
  · rw [length,fetch,List.length_ofFn]
  intro i hx hy
  rw [fetch,List.length_ofFn] at hx
  have pos : lo+i < xs.length := by omega
  simp only [fetch,List.getElem_ofFn,portion,List.getElem_drop,List.getElem_take]
  rw [ok.reach (by omega),show xs.length-(xs.length-(lo+i)) = lo+i by omega,
    List.getElem?_eq_getElem pos]
  rfl

theorem fetchCount (t : LZ.Tape) (size lo hi : Nat) :
    (fetch t size lo hi).length = min hi size-lo := by simp [fetch]

end RCompress.Container.Rolling
