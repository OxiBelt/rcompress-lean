import RCompress.Experiments.TradeFile
import RCompress.Formats.Shared.WriteGroup

namespace RCompress.Shared.Group.Real
open Wire Brotli Resize Retention Common

def files (d : Nat) : File := ⟨List.replicate d 0,Sharp.tables⟩

def address (i d : Nat) := size i+d+1

def sample (w : Window) (d t : Nat) : Input :=
  let n := w.size+t
  let decl := Sharp.commandEnd w.large (address w.bits d)
  ⟨pack (w.wire ++ Sharp.fill w.wire.length n decl),n+4⟩

def client (w : Window) (d t : Nat) :=
  Client.source w.bits (Selection.ceiling w) d [⟨w.size+t,address w.bits d⟩]

theorem size_eq (s : Standard) (d : Nat) : ((files d).compile s).lz.size = d := by
  simp [File.compile,files]

theorem dictionary {d : Nat} {large : Bool} (size : d ≤ maxPrefix large) :
    File.WireWord large (files d) (files d).put := by
  apply File.read_iff.mp
  exact File.roundtrip ⟨by simpa [files] using size,Sharp.valid_tables⟩

variable {w : Window} {d t : Nat}

theorem row (s : Standard) (win : w.Valid true)
    (on : (Sharp.params w.large).allowed (One.tag (address w.bits d))) (t : Nat) :
    ∃ r : Record, r.Valid s (files d) ∧ r.input = sample w d t ∧ r.client = client w d t := by
  let e := environment s.context ((files d).compile s) w
  have eq : e.window+e.sources.lz.size+1 = address w.bits d := by
    change size w.bits+((files d).compile s).lz.size+1 = _
    rw [size_eq];rfl
  have lookup (ctx : Nat) : e.sources.order ctx = some [Sharp.table] := rfl
  let n := w.size+t
  let dist := address w.bits d
  let body := Sharp.fill w.wire.length n (Sharp.commandEnd w.large dist)
  obtain ⟨out,mark,proof,length⟩ := Sharp.through (e := e) (left := n)
    n (Nat.le_add_right ..) eq lookup on {} w.wire.length (by simp)
  let p : Report := ⟨w,summary w.size d [⟨n,dist⟩],FirstPad.split mark body⟩
  refine ⟨⟨sample w d t,p,out.bytes.toList⟩,
    ⟨?_,win,_,_,_,_,proof,rfl,rfl,?_,rfl⟩,rfl,?_⟩
  · simp [sample,length,n]
  · rw [size_eq]
  · simp only [Record.client,p,client,Client.source,accumulate_eq]
    rfl

end RCompress.Shared.Group.Real
