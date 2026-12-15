import RCompress.Algorithms.Waves.DelaySearch
import RCompress.Algorithms.Waves.IssueFold

namespace RCompress.LZ.Wave.Rebase.Buffer
open Policy

variable {α : Type} (emit : α → UInt8 → α)

def run (menu : List Mode) (h : Bytes) (ts : List Token) (q : Choice) (s : α) :=
  Shortcut.Bands.feed (push emit menu q.history) q.history
    (some (start q.history h q.tasks s)) ts

def finish (z : Option (State α)) : Option α := do
  let done ← z
  guard (done.todo.isEmpty && done.buffer.isEmpty)
  return done.sink

def consume (p : Limits) (h : Bytes) (credit : Nat) (ts : List Token) (menu : List Mode)
    (f : Fee) (budget allowed lagCap : Nat) (s : α) : Option α := do
  guard (check p h.length credit ts)
  let q ← Delay.choose lagCap ts menu f budget (min p.window allowed)
  finish (run emit menu h ts q s)

variable {ts : List Token} {p : Limits} {h out : Bytes} {menu : List Mode}
    {f : Fee} {q : Choice} {credit budget allowed b : Nat}

theorem executed (valid : Expands p h ts out)
    (ok : Delay.Certified h ts menu f b budget allowed out q) (s : α) :
    run emit menu h ts q s = some (start q.history (h++out) [] (out.foldl emit s)) := by
  rw [run,Shortcut.Bands.fused]
  exact complete emit s ok.legal (Nat.le_of_eq ok.demand_eq) (ok.member.read valid)

theorem completeSink (valid : Expands p h ts out)
    (ok : Delay.Certified h ts menu f b budget allowed out q) (s : α) :
    finish (run emit menu h ts q s) = some (out.foldl emit s) := by
  rw [executed emit valid ok];rfl

theorem approved (valid : Expands p h ts out) (fit : out.length ≤ credit) (s v : α) :
    consume emit p h credit ts menu f budget allowed b s = some v ↔
      Delay.Observed h ts menu f b budget (min p.window allowed) ∧
      out.foldl emit s = v := by
  have checked := Wave.enough valid fit
  rw [consume,checked]
  change (Delay.choose b ts menu f budget _).bind _ = some v ↔ _
  have info := Delay.correct valid menu f b budget (min p.window allowed)
  cases hit : Delay.choose b ts menu f budget (min p.window allowed) with
  | none =>
    rw [hit] at info
    exact iff_of_false (by intro h;cases h) (fun h => info h.1)
  | some choice =>
    rw [hit] at info
    change Delay.Certified _ _ _ _ _ _ _ _ _ at info
    have good : Delay.Possible ts menu f b budget (min p.window allowed) :=
      ⟨_,info.member,_,info.legal,(Buffer.exact info.legal (Nat.le_of_eq info.demand_eq)
        (info.member.read valid)).mp info.lag,Nat.le_trans (Nat.le_of_eq info.price) info.met⟩
    have observed := (Delay.exact valid).mpr (Delay.possible.mp good)
    rw [Option.bind_some,completeSink emit valid info,Option.some.injEq,and_iff_right observed]

end RCompress.LZ.Wave.Rebase.Buffer

namespace RCompress.LZ.Wave.Rebase.Buffer

variable {α : Type} (emit : α → UInt8 → α) {ts : List Token} {p : Limits}
    {h out : Bytes} {menu : List Mode} {f : Fee} {credit budget allowed b : Nat}

theorem contract (s v : α) :
    consume emit p h credit ts menu f budget allowed b s = some v ↔
      ∃ out, Expands p h ts out ∧ out.length ≤ credit ∧
        Delay.Observed h ts menu f b budget (min p.window allowed) ∧ out.foldl emit s = v := by
  constructor
  · intro hit
    cases checkResult : check p h.length credit ts with
    | false =>
      rw [consume,checkResult] at hit
      contradiction
    | true =>
      obtain ⟨u,live,fit⟩ := Wave.complete checkResult
      exact ⟨u,live,fit,(approved emit live fit s v).mp hit⟩
  · rintro ⟨u,live,fit,ok,eq⟩
    exact (approved emit live fit s v).mpr ⟨ok,eq⟩

def prepend (s : Bytes) (x : UInt8) := x::s

def decode (p : Limits) (h : Bytes) (credit : Nat) (ts : List Token) (menu : List Mode)
    (f : Fee) (budget allowed b : Nat) :=
  (consume prepend p h credit ts menu f budget allowed b []).map List.reverse

theorem reversed (v s : Bytes) : v.foldl prepend s = v.reverse ++ s := by
  induction v generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.reverse_cons,List.append_assoc,List.singleton_append];rfl

theorem accept : decode p h credit ts menu f budget allowed b = some out ↔
    Expands p h ts out ∧ out.length ≤ credit ∧
    Delay.Observed h ts menu f b budget (min p.window allowed) := by
  rw [decode,Option.map_eq_some_iff]
  simp only [contract,reversed,List.append_nil]
  constructor
  · rintro ⟨_,⟨v,valid,fit,ok,rfl⟩,eq⟩
    rw [List.reverse_reverse] at eq
    subst out;exact ⟨valid,fit,ok⟩
  · rintro ⟨live,fit,ok⟩
    exact ⟨_,⟨out,live,fit,ok,rfl⟩,List.reverse_reverse _⟩

end RCompress.LZ.Wave.Rebase.Buffer

namespace RCompress.LZ.Wave.Rebase.Buffer

variable {p : Limits} {ts : List Token} {menu : List Mode} {m : Mode}
    {h out : Bytes} {credit : Nat}

theorem fallback (valid : Expands p h ts out) (fit : out.length ≤ credit)
    (yes : m ∈ menu) (wide : 0 < m.width) (f : Fee) (b : Nat) :
    Delay.Observed h ts menu f b (credit*f m) p.window := by
  have mem : Delay.narrow b m ∈ Delay.options b menu := List.mem_map.mpr ⟨_,yes,rfl⟩
  have pos : 0 < (Delay.narrow b m).width := Nat.lt_min.mpr ⟨wide,Nat.succ_pos _⟩
  obtain ⟨xs,ok,tasks,live,low⟩ := Policy.fallback valid fit mem pos (Delay.fee b menu f)
  have le := (Delay.source mem f).2.2 m yes rfl
  exact (Delay.exact valid).mpr ⟨xs,ok,tasks,live,Nat.le_trans low (Nat.mul_le_mul_left credit le)⟩

theorem scalar (yes : m ∈ menu) (wide : 0 < m.width) (f : Fee) (p : Limits)
    (h : Bytes) (credit : Nat) (ts : List Token) (b : Nat) :
    decode p h credit ts menu f (credit*f m) p.window b = scalarRead p h credit ts := by
  cases eq : scalarRead p h credit ts with
  | some out =>
    have ⟨valid,fit⟩ := accepted.mp eq
    exact accept.mpr ⟨valid,fit,by rw [Nat.min_self];exact fallback valid fit yes wide f b⟩
  | none =>
    cases hit : decode p h credit ts menu f (credit*f m) p.window b with
    | none => rfl
    | some out =>
      obtain ⟨valid,fit,_⟩ := accept.mp hit
      have bad := accepted.mpr ⟨valid,fit⟩
      rw [eq] at bad;contradiction

end RCompress.LZ.Wave.Rebase.Buffer
