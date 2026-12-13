import RCompress.Formats.Deflate.BodyPath
import RCompress.Formats.Deflate.TreePath
import RCompress.Formats.Deflate.Blocks

namespace RCompress.Deflate.Live
open Wire LZ RCompress.Deflate.Dynamic

/-- Pure tokenization. Stored octets become literal tokens. -/
inductive UnitBlock (rule : Rule) (pos : Nat) : Bool → List Token → Bits → Prop where
  | stored {last out raw} : Stored.Spec (padding (pos+3)) out raw →
      UnitBlock rule pos last (out.map Token.lit) (last::false::false::raw)
  | fixed {last ts body} : BodySpec fixedLL fixedD ts body →
      UnitBlock rule pos last ts (last::true::false::body)
  | dynamic {last b fields ts body} : HeaderSpec rule b fields → BodySpec b.ll b.dd ts body →
      UnitBlock rule pos last ts (last::false::true::(fields++body))

variable {rule : Rule} {pos w : Nat} {last : Bool} {h out : Bytes} {ts ys : List Token}
  {bs tail : Bits}

theorem block_eq : Block rule w pos h last out bs ↔
    ∃ ts, UnitBlock rule pos last ts bs ∧ Expands (Fused.policy w) h ts out := by
  constructor
  · intro b
    cases b with
    | stored raw => exact ⟨_,.stored raw,literals ..⟩
    | fixed spec =>
      obtain ⟨_,code,path⟩ := spec
      exact ⟨_,.fixed code,path⟩
    | dynamic header spec =>
      obtain ⟨_,code,path⟩ := spec
      exact ⟨_,.dynamic header code,path⟩
  · rintro ⟨ts,code,path⟩
    cases code with
    | stored raw =>
      have eq := path.unique (literals ..)
      subst out
      exact .stored raw
    | fixed bits => exact .fixed ⟨_,bits,path⟩
    | dynamic head bits => exact .dynamic head ⟨_,bits,path⟩

theorem phase (pos : Nat) : padding (pos%8+3) = padding (pos+3) := by
  unfold padding;omega

theorem begin_path {e : Entry} (take : Begins (pos%8) e bs)
    (later : Path rule (pos+bs.length) (opened e) tail ys) :
    Path rule pos .entry (bs++tail) ys :=
  Path.push (u := ⟨opened e,none⟩) (ys := ys) ⟨e,take,rfl⟩ later

theorem UnitBlock.then_path (first : UnitBlock rule pos last ts bs)
    (later : Path rule (pos+bs.length) (finish last) tail ys) :
    Path rule pos .entry (bs++tail) (ts++ys) := by
  cases first with
  | @stored data raw enc =>
    cases enc with
    | @block gap len inv inverse pad a b eq =>
      have start : Begins (pos%8) (.stored last data.length) (last::false::false::(gap++len++inv)) :=
        .plain (pad.trans (phase _).symm) a b eq
      have next := emit_bytes (out := data) (pos := pos+(last::false::false::(gap++len++inv)).length)
        (last := last) (tail := tail) (ys := ys) (rule := rule) (by
          rw [show pos+(last::false::false::(gap++len++inv)).length+(unpack data).length =
            pos+(last::false::false::(gap++len++inv++unpack data)).length by simp;omega]
          exact later)
      simpa only [List.cons_append,List.append_assoc] using begin_path start next
  | @fixed ts body code =>
    have start := Begins.fixed (pos := pos%8) last
    have next := emit_codes (c := Live.fixed) (pos := pos+3) (last := last) (tail := tail)
      (ys := ys) (rule := rule) code (by
        rw [show pos+3+body.length = pos+(last::true::false::body).length by simp;omega];exact later)
    simpa only [List.cons_append,List.nil_append] using begin_path start next
  | @dynamic book fields ts body head code =>
    obtain ⟨c,m,part,runs,desc,widths,rfl⟩ := header_split head
    have start := Begins.counts (pos := pos%8) last c
    let q := pos+(last::false::true::c.bits).length
    have coded := emit_codes (c := Live.dynamic book) (pos := q+(part++runs).length)
      (last := last) (tail := tail) (ys := ys) (rule := rule) code (by
        rw [show q+(part++runs).length+body.length =
          pos+(last::false::true::((c.bits++(part++runs))++body)).length by unfold q;simp;omega]
        exact later)
    have seen := emit_fields (pos := q) desc widths coded
    simpa only [List.cons_append,List.append_assoc] using begin_path start seen

end RCompress.Deflate.Live
