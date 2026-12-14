import RCompress.Formats.Brotli.ReadProgram
import RCompress.Formats.Brotli.WindowImage
import RCompress.Formats.Brotli.BrotliPatch

namespace RCompress.Brotli.Bridge
open Wire Resize

def serialize (w : Window) (rs : List Row) :=
  pack (w.wire ++ render w.large w.wire.length rs)

structure Image where
  source : Window
  rows : List Row
  history : History
  demand : Nat

def Image.Valid (t : ContextTables) (d : Sources) (shared : Bool) (limit : Nat)
    (file : Bytes) (p : Image) :=
  p.source.Valid shared ∧ p.history.bytes.size ≤ limit ∧
    ∃ ss, Program (environment t d p.source) {} p.history p.rows ss ∧
      p.demand = bound ss ∧ file = serialize p.source p.rows

def parse (t : ContextTables) (d : Sources) (shared : Bool) (limit : Nat) (file : Bytes) :
    Option Image := do
  let (w,bs) ← (window shared).run (unpack file)
  let r ← readProgram (environment t d w) w.wire.length {} limit bs.length bs
  if r.rest.length < 8 ∧ r.rest = List.replicate r.rest.length false then
    some ⟨w,r.value,r.output,r.demand⟩
  else none

variable {t : ContextTables} {d : Sources} {shared : Bool} {k : Nat}
  {file : Bytes} {p : Image}

theorem parse_sound (yes : parse t d shared k file = some p) :
    p.Valid t d shared k file := by
  obtain ⟨⟨w,bs⟩,head,more⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨r,read,endEq⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨size,_,ss,run,body,peak⟩ := program_sound read
  split at endEq
  next fill =>
    cases endEq
    refine ⟨window_valid head,?_,ss,run,peak,?_⟩
    · change _ ≤ 0+k at size
      exact Nat.zero_add k ▸ size
    · have start := original head
      rw [body] at start
      have n := congrArg List.length start
      simp only [List.length_append,unpack_length,environment] at n
      have pad : padding (w.wire ++ render w.large w.wire.length r.value).length =
          r.rest.length := by
        rw [padding,List.length_append];omega
      apply unpack_injective
      dsimp only
      rw [serialize,unpack_pack,align,pad,← fill.2,List.append_assoc]
      exact start
  next => contradiction

theorem parse_complete (valid : p.Valid t d shared k file) :
    parse t d shared k file = some p := by
  obtain ⟨win,room,ss,run,peak,rfl⟩ := valid
  let data := render p.source.large p.source.wire.length p.rows
  let pad := List.replicate (padding (p.source.wire ++ data).length) false
  have enough : p.rows.length ≤ (data ++ pad).length :=
    Nat.le_trans (run.bounded.2.2 p.source.wire.length) (by simp [data,environment])
  have credit : p.history.bytes.size ≤ ({} : History).bytes.size+k := by simpa using room
  have read := run.read credit enough p.source.wire.length pad
  have last : pad.length < 8 := by
    rw [show pad.length = padding (p.source.wire ++ data).length from List.length_replicate]
    exact Nat.mod_lt _ (by decide)
  have eq : pad = List.replicate pad.length false := by simp [pad]
  rw [parse,serialize,unpack_pack,align,List.append_assoc,window_read win]
  change (readProgram (environment t d p.source) p.source.wire.length {} k
    (data ++ pad).length (data ++ pad)).bind _ = _
  change readProgram _ _ _ _ _ (data ++ pad) = _ at read
  rw [read,Option.bind_some,ite_eq_left (And.intro last eq),← peak]

theorem parse_iff : parse t d shared k file = some p ↔ p.Valid t d shared k file :=
  ⟨parse_sound,parse_complete⟩

end RCompress.Brotli.Bridge
