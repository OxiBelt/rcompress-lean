import RCompress.Formats.Zstd.FrameAdmission

namespace RCompress.Zstd.Retarget

def Delivers (p : Policy) (g : Goal) (z : Packet) (body tr out : Bytes)
    (allow : Forms) (r : RawHeader) :=
  r.desc.unused = false ∧ ∃ f, allow f = true ∧ Supports p g z body tr out f r

def Possible (p : Policy) (g : Goal) (z : Packet) (body tr out : Bytes)
    (allow : Forms) (c : Cost) :=
  ∃ r, Delivers p g z body tr out allow r ∧ c = cost r

variable {p : Policy} {g : Goal} {z : Packet} {body tr out : Bytes}
  {r : RawHeader} {allow : Forms} {q : Request}

theorem delivered (ok : source p z body tr out) (got : inspect p g z = some q)
    (mem : r ∈ menu q allow) : Delivers p g z body tr out allow r := by
  obtain ⟨⟨f,on,spec⟩,unused⟩ := selected mem
  exact ⟨unused,f,on,(exact ok got).mp spec⟩

theorem optimal (ok : source p z body tr out) (got : inspect p g z = some q)
    (allow : Forms) (c : Cost) :
    c ∈ (frontier q allow).map cost ↔ Cost.Efficient (Possible p g z body tr out allow) c := by
  have sub : ∀ d, Possible p g z body tr out allow d → Achieved q allow d := by
    rintro _ ⟨s,⟨_,f,on,yes⟩,rfl⟩
    exact ⟨s,⟨f,on,(exact ok got).mpr yes⟩,rfl⟩
  have reaches : ∀ d, Achieved q allow d →
      ∃ e, Possible p g z body tr out allow e ∧ e.NoWorse d := by
    rintro _ ⟨s,yes,rfl⟩
    obtain ⟨t,mem,le⟩ := cover yes
    exact ⟨_,⟨t,delivered ok got mem,rfl⟩,le⟩
  rw [pareto,Cost.frontier_eq sub reaches]

theorem Delivers.emit (d : Delivers p g z body tr out allow r) :
    FrameSpec (z.withHeader r) (r.bytes ++ (body ++ tr)) ∧
    ∀ rule, g.requires rule → FrameOutput (g.apply p rule) (z.withHeader r) out := by
  obtain ⟨_,_,_,valid,_,_,_,_,blocks,tail,run⟩ := d
  have tag := header_shape.mpr ⟨r,valid,rfl,rfl⟩
  exact ⟨by rw [← List.append_assoc]; exact .standard tag blocks tail,run⟩

theorem Delivers.stream (d : Delivers p g z body tr out allow r) {rule}
    (required : g.requires rule) :
    Stream (g.apply p rule) (r.bytes ++ (body ++ tr)) out := by
  obtain ⟨wire,ok⟩ := d.emit
  have positive := wire.progress
  exact ⟨List.ne_nil_of_length_pos (by omega),[z.withHeader r],
    by simpa using Series.cons wire Series.empty,
    by simpa using Joined.cons (ok _ required) Joined.nil⟩

end RCompress.Zstd.Retarget
