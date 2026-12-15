import RCompress.Algorithms.Waves.DirectSearch
import RCompress.Spec.Bellman

namespace RCompress.LZ.Wave.Joint.Flat

def tariff (f : Bellman.Price) (extra : Nat) : Tariff Unit Unit where
  initial := ()
  offers t _ := [⟨(),(),f t⟩]
  finish _ := some extra

def payload (f : Bellman.Price) (ts : List Token) : Encoding Unit Unit :=
  ⟨(),List.replicate ts.length (),Bellman.sum f ts⟩

variable {f : Bellman.Price} {extra : Nat} {ts : List Token} {e : Encoding Unit Unit}

theorem single : (tariff f extra).all ts = [payload f ts] := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [Tariff.all,ih]
    simp [tariff,Tariff.prepend,payload,List.replicate_succ,Bellman.sum]

theorem unique : (tariff f extra).Encodes ts e ↔ e = payload f ts := by
  rw [← Tariff.exact,single,List.mem_singleton]

theorem price {b : Nat} :
    (tariff f extra).Prices ts b ↔ Bellman.sum f ts+extra = b := by
  simp only [Tariff.Prices,unique,exists_eq_left]
  simp [Tariff.close,payload,tariff]

end RCompress.LZ.Wave.Joint.Flat

namespace RCompress.LZ.Wave.Joint.Flat

abbrev Entry := Solution Unit Unit

def pair (f : Bellman.Price) (extra w cap : Nat) (ts : List Token) : Price :=
  (Bellman.sum f ts + extra,Direct.Period.cost w cap ts)

variable {g : Bellman.Price} {extra w cap : Nat} {ts : List Token}
    {domain : Domain} {p : Limits} {h v : Bytes} {x : Entry} {rows : List Entry}

theorem projection (sound : Sound domain p h v) (wide : 0 < w)
    (ok : Real (tariff g extra) domain w cap x) :
    x.price = pair g extra w cap x.tokens := by
  obtain ⟨member,code,charge,_,_,tasks⟩ := ok
  have eq := price.mp (show (tariff g extra).Prices x.tokens x.price.1 from ⟨_,code,charge⟩)
  have active := Direct.live (Shortcut.accurate cap (sound _ member)) wide
  have length := (Direct.optimal active).2.1
  rw [← Direct.Period.witness_eq,← Direct.Period.result (sound _ member) wide] at length
  exact Prod.ext eq.symm (tasks.symm.trans length)

theorem achievable (sound : Sound domain p h v) (wide : 0 < w)
    (inside : domain ts) (enough : Rebase.required ts ≤ cap) :
    Attained (tariff g extra) domain w cap (pair g extra w cap ts) := by
  have valid := sound _ inside
  have active := Direct.live (Shortcut.accurate cap valid) wide
  have ⟨plan,len,_⟩ := Direct.optimal active
  rw [← Direct.Period.result valid wide] at len
  exact ⟨_,inside,price.mpr rfl,_,Rebase.maximal valid enough,_,plan,len⟩

theorem covers (sound : Sound domain p h v) (wide : 0 < w)
    (ok : Answer (tariff g extra) domain w cap rows) (inside : domain ts)
    (enough : Rebase.required ts ≤ cap) :
    ∃ y ∈ rows, Under y.price (pair g extra w cap ts) :=
  ok.covers _ (achievable sound wide inside enough)

theorem full {j : Work} (wide : 0 < j.width) (complete : j.Full)
    (valid : Expands j.limits j.history ts j.source) (room : Rebase.required ts ≤ j.cap)
    (g : Bellman.Price) (extra : Nat) :
    ∃ y ∈ j.solve (tariff g extra), Under y.price (pair g extra j.width j.cap ts) :=
  covers (fun _ h => h) wide (j.full (tariff g extra) wide complete) valid room

theorem possible (j : Work) (wide : 0 < j.width) (complete : j.Full)
    (g : Bellman.Price) (extra : Nat) : j.solve (tariff g extra) ≠ [] := by
  have valid := literals j.limits j.history j.source
  have room (v : Bytes) : Rebase.required (v.map Token.lit) ≤ j.cap := by
    induction v with
    | nil => exact Nat.zero_le _
    | cons _ _ ih => exact ih
  obtain ⟨_,mem,_⟩ := full wide complete valid (room _) g extra
  intro bad;rw [bad] at mem;contradiction

end RCompress.LZ.Wave.Joint.Flat
