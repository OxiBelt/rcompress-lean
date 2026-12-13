import RCompress.Pipeline.MicroInterface

namespace RCompress.Brotli.Micro.Space
open Wire Rolling

def allowed : State → Prop
  | .head e .. | .body e .. | .payload e .. => 2 ≤ e.window
  | .start .. | .done .. => True

def window : Node → Prop
  | .outer u => allowed u
  | .inner t _ => 2 ≤ t.env.window

def Fits (q : Nat) (u : Node) := window u ∧ u.out.size < q

def Clean (bs : Bits) : Node → Prop
  | .outer (.payload _ _ _ (.raw n)) => n = 0 ∨ bs.length < 8
  | _ => True

def Safe (q : Nat) : Signal → Prop
  | .bad => True
  | .stop u r => Fits q u ∧ Clean r u
  | .move u _ => Fits q u
  | .emit x next _ => window (next ()) ∧ (next ()).out.size = 0 ∧ x.first.size ≤ q

variable {sent : Bytes} {q : Nat} {u : Node} {b : Bank} {e : Environment} {bs : Bits}

theorem drain (u : Node) : window u.drain = window u ∧ u.drain.out = #[] := by
  cases u with
  | inner => exact ⟨rfl,rfl⟩
  | outer s => cases s <;> exact ⟨rfl,rfl⟩

theorem kick_ok (room : window u) (fits : u.out.size ≤ q) (r : Bits) :
    Safe q (kick q u r) := by
  rw [kick];split
  next => exact ⟨(drain u).1.symm ▸ room,by rw [(drain u).2];rfl,fits⟩
  next no => exact ⟨room,Nat.lt_of_not_ge no⟩

theorem ship {x : Request} (wide : 2 ≤ x.env.window) (fits : x.before.tape.out.size < q)
    (r : Bits) : Safe q (shipment x r) := ⟨wide,rfl,Nat.le_of_lt fits⟩

theorem after (e : Environment) (b : Bank) (last : Bool) (wide : 2 ≤ e.window) :
    allowed (close e b last) ∧ (close e b last).pending = b.tape.out := by
  cases last
  · exact ⟨wide,rfl⟩
  · exact ⟨trivial,rfl⟩

theorem adjusted {h : History} {f : Resume.Effect} (ok : b.Valid (capacity e) sent h)
    (room : access e h.bytes.size f) (good : Rolling.positive f) :
    (b.commit e f).tape.out.size = b.tape.out.size + f.length := by
  simp [ok.cycle room good,Bank.add,LZ.Tape.out_size,Source.exactSize,generated]

end RCompress.Brotli.Micro.Space
