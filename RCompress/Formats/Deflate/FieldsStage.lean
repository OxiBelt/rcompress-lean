import RCompress.Formats.Deflate.Entry

namespace RCompress.Deflate.Live
open Wire RCompress.Deflate.Dynamic

def remainingMeta (rule : Rule) (c : Counts) : Reader Metadata :=
  fun bs => readMeta rule (c.bits++bs)

def Describes (rule : Rule) (c : Counts) (m : Metadata) (bs : Bits) :=
  MetaSpec rule m (c.bits++bs)

variable {rule : Rule} {c : Counts} {m : Metadata} {bs : Bits}

theorem meta_size_bound (v : MetaSpec rule m bs) : 26 ≤ bs.length ∧ bs.length ≤ 71 := by
  obtain ⟨range,rfl⟩ := meta_encoding.mp v
  unfold Metadata.valid at range
  rw [meta_size];omega

theorem split_meta (v : MetaSpec rule m bs) :
    ∃ counts : Counts, ∃ tail, bs = counts.bits++tail ∧ Describes rule counts m tail := by
  have len := (meta_size_bound v).1
  have eq : (bs.take 14).length = 14 := by rw [List.length_take];omega
  exact ⟨⟨_,eq⟩,bs.drop 14,(List.take_append_drop ..).symm,by
    change MetaSpec _ _ (bs.take 14++bs.drop 14)
    rwa [List.take_append_drop]⟩

theorem descriptor_size (v : Describes rule c m bs) : 12 ≤ bs.length ∧ bs.length ≤ 57 := by
  have := meta_size_bound v
  rw [List.length_append,c.sized] at this;omega

theorem descriptor_exact (rule : Rule) (c : Counts) :
    Exact (remainingMeta rule c) (Describes rule c) := by
  intro bs m rest
  rw [remainingMeta,meta_iff]
  constructor
  · rintro ⟨full,valid,eq⟩
    have len := (meta_size_bound valid).1
    have le : c.bits.length ≤ full.length := by rw [c.sized];omega
    have leading := congrArg (List.take c.bits.length) eq
    rw [List.take_left,List.take_append_of_le_length le] at leading
    have same : full = c.bits++full.drop c.bits.length := by
      conv => rhs;lhs;rw [leading]
      exact (List.take_append_drop ..).symm
    rw [same,List.append_assoc] at eq
    exact ⟨_,by rw [Describes,← same];exact valid,List.append_inj_right eq rfl⟩
  · rintro ⟨tail,spec,rfl⟩
    exact ⟨_,spec,(List.append_assoc ..).symm⟩

theorem run_bound (m : Metadata) (s : Nat) : (m.alphabet.word s).length ≤ 7 := by
  change (PrefixCode.word .shorterFirst (scatter m.fields) s).length ≤ 7
  rw [PrefixCode.book_size,PrefixCode.width]
  cases hit : (scatter m.fields)[s]? with
  | none => exact Nat.zero_le _
  | some w => exact m.safe.2 _ (List.mem_of_getElem? hit)

theorem command_size {r : Run} {prev : Option Nat} (ok : r.Valid m.alphabet prev) :
    0 < (r.bits m.alphabet).length ∧ (r.bits m.alphabet).length ≤ 14 := by
  have := m.alphabet.progress ok.1
  have := run_bound m r.symbol
  rw [Run.bits,List.length_append,low_length,countBits]
  repeat' first | omega | split

end RCompress.Deflate.Live
