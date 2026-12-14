import RCompress.Formats.Brotli.ModeProfile

namespace RCompress.Brotli.Bridge
open Wire Resize

def Image.Allows (p : Image) (shared : Bool) (w : Window) :=
  w.Valid shared ∧ min p.source.size p.demand = min w.size p.demand

instance (p : Image) (shared : Bool) (w : Window) : Decidable (p.Allows shared w) := by
  unfold Image.Allows Window.Valid
  infer_instance

def convert (t : ContextTables) (d : Sources) (shared target : Bool)
    (k : Nat) (w : Window) (xs : Bytes) : Option Bytes := do
  let p ← parse t d shared k xs
  if p.Allows target w then some (serialize w p.rows) else none

variable {t : ContextTables} {d : Sources} {shared target : Bool} {k : Nat}
  {file dest : Bytes} {p : Image} {w : Window}

theorem Image.Valid.move (ok : p.Valid t d shared k file) (legal : p.Allows target w) :
    Image.Valid t d target k (serialize w p.rows) {p with source := w} := by
  obtain ⟨_,credit,ss,run,peak,_⟩ := ok
  obtain ⟨valid,agree⟩ := legal
  rw [peak] at agree
  have stable : Stable d.lz.size p.source.size w.size ss := characterize.mpr agree
  exact ⟨valid,credit,ss,run.move stable w.large,peak,rfl⟩

theorem convert_iff :
    convert t d shared target k w file = some dest ↔
    ∃ p : Image, p.Valid t d shared k file ∧ p.Allows target w ∧ dest = serialize w p.rows := by
  rw [convert,Option.bind_eq_bind,Option.bind_eq_some_iff]
  apply exists_congr
  intro p
  rw [parse_iff]
  split <;> simp_all [eq_comm]

theorem convert_inverse (yes : convert t d shared target k w file = some dest) :
    ∃ p, parse t d shared k file = some p ∧
      parse t d target k dest = some {p with source := w} ∧
      decode t d shared k file = some p.history.bytes.toList ∧
      decode t d target k dest = some p.history.bytes.toList ∧
      convert t d target shared k p.source dest = some file := by
  obtain ⟨p,ok,legal,rfl⟩ := convert_iff.mp yes
  have new := ok.move legal
  refine ⟨p,parse_complete ok,parse_complete new,ok.decoded,new.decoded,
    convert_iff.mpr ⟨_,new,⟨ok.1,legal.2.symm⟩,?_⟩⟩
  obtain ⟨_,_,_,_,_,eq⟩ := ok
  exact eq

theorem convert_same (ok : p.Valid t d shared k file) :
    convert t d shared shared k p.source file = some file := by
  refine convert_iff.mpr ⟨p,ok,⟨ok.1,rfl⟩,?_⟩
  obtain ⟨_,_,_,_,_,eq⟩ := ok
  exact eq

/-- Every accepted ordinary stream has a simultaneous extension at
    the same exponent. Passing a new source bundle is outside this theorem. -/
theorem promote {out : Bytes} (yes : decode t d false k file = some out) :
    ∃ p, parse t d false k file = some p ∧
      convert t d false true k {p.source with large := true} file =
        some (serialize {p.source with large := true} p.rows) := by
  rw [← all_ordinary,Option.map_eq_some_iff] at yes
  obtain ⟨p,read,_⟩ := yes
  have valid := parse_sound read
  have legal := valid.1
  have hi : p.source.bits ≤ 62 := by
    have := legal.2
    split at this <;> omega
  refine ⟨_,read,convert_iff.mpr ⟨_,valid,⟨⟨legal.1,?_⟩,rfl⟩,rfl⟩⟩
  exact And.intro rfl hi

theorem extended (valid : w.Valid shared) : w.Valid true := by
  refine ⟨valid.1,?_⟩
  have ok := valid.2
  split at ok
  next eq => rw [ite_eq_left eq]; exact ⟨rfl,ok.2⟩
  next ne => rwa [ite_eq_right ne]

theorem aligned_modes (ok : p.Valid t d shared k file) (valid : w.Valid target) :
    p.Allows target w ↔
      if p.source.size < p.demand then w.bits = p.source.bits else
        exponent p.demand ≤ w.bits := by
  obtain ⟨source,_,ss,_,peak,_⟩ := ok
  have proof := Resize.all (lz := d.lz.size) (ss := ss) (x := extended source) (y := extended valid)
  rw [Image.Allows,and_iff_right valid,peak,← characterize (k := d.lz.size)]
  exact proof

end RCompress.Brotli.Bridge
