import RCompress.Formats.Brotli.ObserveSequence
import RCompress.Formats.Brotli.ProfileSource

namespace RCompress.Brotli.Observe
open Wire Resize

structure Measurement (σ : Type) where
  source : Window
  state : σ
  leading : Nat
  decoded : Bytes

variable {σ : Type} (push : Window → σ → Site → σ) (seed : σ)

def gather (ctx : ContextTables) (src : Sources) (shared : Bool) (k : Nat) (xs : Bytes) :
    Option (Measurement σ) := do
  let (w,bs) ← (window shared).run (unpack xs)
  let e := environment ctx src w
  let p := 8*xs.length-bs.length
  let r ← sequence (push w) e p {} k seed bs.length bs
  let unused := r.seen.rest
  if unused.length < 8 ∧ unused = List.replicate unused.length false then
    let n := r.mark.getD (bs.length-unused.length)
    some ⟨w,r.seen.state,n,r.seen.output.bytes.toList⟩
  else none

theorem output (ctx : ContextTables) (src : Sources) (shared : Bool) (k : Nat) (xs : Bytes) :
    (gather push seed ctx src shared k xs).map Measurement.decoded = decode ctx src shared k xs := by
  rw [gather,decode,decodeWith]
  cases (window shared).run (unpack xs) with
  | none => rfl
  | some pair =>
    obtain ⟨w,bs⟩ := pair
    let e := environment ctx src w
    let pos := 8*xs.length-bs.length
    let step := push w
    have left := sequence_eq step e pos {} k seed bs.length bs
    unfold blocks at left
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [← left]
    cases sequence step e pos {} k seed bs.length bs with
    | none => rfl
    | some r =>
      simp only [Option.map_some,Option.bind_some,Sample.forget]
      split <;> rfl

variable {t : ContextTables} {d : Sources} {shared : Bool} {k : Nat}
  {xs : Bytes} {w : Window} {h : History} {bs : Bits} {ss : List Site}
  {mark : Option Nat} {m : Measurement σ}

theorem compute (win : w.Valid shared)
    (trace : Tracked (environment t d w) w.wire.length {} h bs ss mark)
    (credit : h.bytes.size ≤ k) :
    gather push seed t d shared k (pack (w.wire ++ bs)) =
      some ⟨w,ss.foldl (push w) seed,FirstPad.split mark bs,h.bytes.toList⟩ := by
  let pad := List.replicate (padding (w.wire ++ bs).length) false
  have count : 8*(pack (w.wire++bs)).length-(bs++pad).length = w.wire.length := by
    have size := congrArg List.length (unpack_pack (w.wire++bs))
    simp only [unpack_length,align,List.length_append] at size
    unfold pad
    simp only [List.length_append]
    omega
  have seen := read_sequence (push w) trace
    (by simpa using credit : h.bytes.size ≤ ({} : History).bytes.size+k)
    (by simp : bs.length ≤ (bs++pad).length) pad seed
  have short : pad.length < 8 := by
    unfold pad
    rw [List.length_replicate]
    exact Nat.mod_lt _ (by decide)
  have zero : pad = List.replicate pad.length false := by simp [pad]
  rw [gather,unpack_pack,align,List.append_assoc,window_read win]
  simp only [Option.bind_eq_bind,Option.bind_some]
  change (sequence _ _ (8*(pack (w.wire++bs)).length-(bs++pad).length) _ _ _
    (bs++pad).length (bs++pad)).bind _ = _
  rw [count,seen,Option.bind_some,ite_eq_left (And.intro short zero)]
  unfold pad
  simp only [List.length_append,Nat.add_sub_cancel,FirstPad.split]

theorem recover (got : gather push seed t d shared k xs = some m) :
    m.source.Valid shared ∧ m.decoded.length ≤ k ∧
      ∃ h bs ss mark,
      Tracked (environment t d m.source) m.source.wire.length {} h bs ss mark ∧
      xs = pack (m.source.wire++bs) ∧ m.decoded = h.bytes.toList ∧
      m.state = ss.foldl (push m.source) seed ∧ m.leading = FirstPad.split mark bs := by
  have yes := output push seed t d shared k xs
  rw [got,Option.map_some] at yes
  have decoded := decode_iff.mp yes.symm
  obtain ⟨p,read⟩ := Resize.exists_iff.mpr decoded
  obtain ⟨⟨win,h,bs,ss,mark,tr,bytes,rfl,_,_⟩,credit⟩ := Resize.sound read
  rw [bytes,Array.length_toList] at credit
  rw [compute push seed win tr credit] at got
  cases got
  exact ⟨win,by simpa using credit,_,_,_,_,tr,rfl,rfl,rfl,rfl⟩

end RCompress.Brotli.Observe
