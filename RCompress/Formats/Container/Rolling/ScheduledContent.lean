import RCompress.Formats.Container.Rolling.ResolveChannel

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire

theorem both {α β δ ε : Type} {r : α → β → Prop} {s : δ → ε → Prop}
    {x : Option α} {y : Option β} {f : α → Option δ} {g : β → Option ε}
    (old : Option.Rel r x y)
    (step : ∀ a b, r a b → x = some a → Option.Rel s (f a) (g b)) :
    Option.Rel s (x.bind f) (y.bind g) := by
  cases old with
  | none => exact .none
  | some paired => exact step _ _ paired rfl

def decodeItem (policy : Strategy) (p : Policy) (s : Standard) (b : Container.Bank)
    (pos : Nat) (kind : Container.Kind) (old : Running) (limit : Nat)
    (input : Bytes) (codec : Codec) : Option (Running × Bytes) := do
  if codec = .raw then
    if Rolling.stopped old ∧ input.length ≤ limit then some (none,input) else none
  else
    let (ch,n) ← setup policy limit p s b pos kind old codec
    let (dest,out) ← advance ch input n
    return (some ⟨dest,kind.repeatOnly⟩,out)

def SameItem (k : Nat) (a : Running × Bytes) (b : Container.Live × Bytes) :=
  a.2 = b.2 ∧ a.2.length ≤ k ∧ Related (k-a.2.length) a.1 b.1

theorem decodeEq {k : Nat} {x : Running} {y : Container.Live} (ok : Related k x y)
    (policy : Strategy) (p : Policy) (s : Standard) (b : Container.Bank) (pos : Nat)
    (kind : Container.Kind) (input : Bytes) (codec : Codec) :
    Option.Rel (SameItem k) (Rolling.decodeItem policy p s b pos kind x k input codec)
      (Container.decodeItem p s b pos kind y k input codec) := by
  simp only [Rolling.decodeItem,Container.decodeItem,sameStop ok,Option.bind_eq_bind]
  split
  · split
    next yes => exact .some ⟨rfl,yes.2,.none⟩
    next => exact .none
  · apply both (setupEq ok policy p s b pos kind codec)
    rintro ⟨a,n⟩ ⟨c,m⟩ ⟨link,e⟩ _
    change n = m at e
    subst m
    apply both (link.step input n)
    rintro ⟨fresh,xs⟩ ⟨ref,ys⟩ ⟨eq,len,pair⟩ hit
    change xs = ys at eq
    change ys.length = n at len
    change Linked (k-n) fresh ref at pair
    obtain ⟨next,cut,_⟩ := link.matched hit
    have debit := cut.amount
    have sent := cut.2.2.1
    refine .some ⟨eq,?_,.some ⟨?_,rfl⟩⟩
    · change xs.length ≤ k
      omega
    · change Linked (k-xs.length) fresh ref
      rwa [eq,len]

end RCompress.Container.Rolling
