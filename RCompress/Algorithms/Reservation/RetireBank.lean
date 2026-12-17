import RCompress.Algorithms.Reservation.GrowingDelivery

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

/-- A terminal syntax state can never request another literal
    context, distance or word. Preserve only the delivered count. -/
def retired (n : Nat) : Bank := {delivered := n}

inductive Complete (q : Settings) (w : Nat) :
    Bytes → Buffer.Control → Bank → History → Prop where
  | live {sent c b h} : Aligned q c w sent b h → Complete q w sent c b h
  | free (h : History) : Complete q w h.bytes.toList (Buffer.init []) (retired h.bytes.size) h

variable {q : Settings} {c : Buffer.Control} {w : Nat} {sent : Bytes}
    {b : Bank} {h : History} {e : Environment}

theorem Complete.bytes (ok : Complete q w sent c b h) :
    h.bytes.toList = sent++b.tape.out.toList := by
  cases ok with
  | live good => exact good.bytes
  | free => simp [retired]

theorem Complete.size (ok : Complete q w sent c b h) : b.size = h.bytes.size := by
  cases ok with
  | live good => exact good.size
  | free => rfl

theorem Complete.retire (ok : Complete q w sent c b h) :
    Complete q w (sent++b.tape.out.toList) (Buffer.init []) (retired b.size) h := by
  rw [← ok.bytes,ok.size]
  exact .free _

theorem terminal (b : Bank) (w : Nat) (bs : Bits) :
    Rolling.read (.done b w) bs = none ∧
    Rolling.read (.done (retired b.size) w) bs = none ∧
    (retired b.size).tape.base.cells.size = 0 ∧ (retired b.size).size = b.size :=
  ⟨rfl,rfl,rfl,rfl⟩

end RCompress.Brotli.Growth
