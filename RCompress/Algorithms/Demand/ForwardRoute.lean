import RCompress.Algorithms.Demand.ForwardBank

namespace RCompress.LZ.Demand

variable {α σ : Type} {bank : Bank α σ} {f : Bytes → α} {op : Updates α}
    {mode : Restore α} {p : Limits}

def Bank.hoist (bank : Bank α σ) (op : Updates α) (m : Restore α) : Runner σ :=
  ⟨List.reverse,bank.consume op m⟩

theorem Bank.hoisted (rule : Preserves op f) (ok : mode.Valid f)
    (room : Room p) (pays : p.window ≤ bank.retain) :
    bank.Suitable f p mode.width (bank.hoist op mode) :=
  fun step => Bank.prepared rule ok step room pays

/-- When length and window are comparable, fall back to staging. -/
def forward (p : Limits) (op : Updates α) (mode : Restore α) :=
  let bank := Wheel.bank α p.window
  let runner := if 2*p.maxLength ≤ p.window+1 then bank.hoist op mode else bank.defer op mode
  route p op mode.width runner

theorem forward_eq (rule : Preserves op f) (ok : mode.Valid f)
    (p : Limits) (h : Bytes) (k : Nat) (ts : List Token) :
    forward p op mode (f []) h k ts = run p op mode (f []) h k ts := by
  unfold forward
  split
  next good => exact route_eq rule ok (Bank.hoisted rule ok good (Nat.le_refl _)) h k ts
  next => exact same_run rule ok p h k ts

end RCompress.LZ.Demand
