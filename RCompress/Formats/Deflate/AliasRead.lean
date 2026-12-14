import RCompress.Formats.Deflate.AliasItem

namespace RCompress.Deflate.Variant
open Wire LZ

def read (ll dd : Alphabet) (bs : Bits) : Option (Item × Bits) := do
  let (sym,r) ← ll.parse bs
  if sym < 256 then return (some (.lit (UInt8.ofNat sym)),r)
  if sym = 256 then return (none,r)
  let (n,r) ← readLength (sym-257) r
  let (idx,r) ← dd.parse r
  let (d,r) ← Band.parse offsets idx r
  return (some (.copy d n),r)

variable {ll dd : Alphabet} {i : Item} {bs rest : Bits}

theorem sound (hit : read ll dd bs = some (i,rest)) :
    ∃ front, Event ll dd i front ∧ bs = front++rest := by
  obtain ⟨⟨s,r⟩,sym,more⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨a,head,rfl⟩ := (ll.reading ..).mp sym
  dsimp only at more
  split at more
  next small =>
    cases more
    exact ⟨_,.normal (.lit (by rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt small];exact head)),rfl⟩
  next bigger =>
    split at more
    next stop => subst s;cases more;exact ⟨_,.normal (.stop head),rfl⟩
    next copy =>
      obtain ⟨⟨n,r⟩,length,tail⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨⟨j,r⟩,symbol,after⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨⟨d,r⟩,offset,done⟩ := Option.bind_eq_some_iff.mp after
      cases done
      obtain ⟨b,len,rfl⟩ := read_iff.mp length
      obtain ⟨c,valid,rfl⟩ := (dd.reading ..).mp symbol
      obtain ⟨lo,hi,rfl,rfl⟩ := (Band.parse_iff distances_valid).mp offset
      have eq : ll.shape (257+(s-257)) a := by rw [Nat.add_sub_cancel' (by omega)];exact head
      exact ⟨_,bundled.mpr ⟨_,_,_,_,_,_,eq,len,valid,
        (Band.extra_iff distances_valid).mpr ⟨lo,hi,rfl,rfl⟩,rfl⟩,by simp [List.append_assoc]⟩

theorem consume (ok : Event ll dd i bs) (tail : Bits) :
    read ll dd (bs++tail) = some (i,tail) := by
  match i with
  | none =>
    rcases encoding.mp ok with ⟨active,rfl⟩|⟨_,eq,_⟩
    · simp [read,emit,ll.parse_word (show ll.active 256 from active)]
    · cases eq
  | some (.lit x) =>
    rcases encoding.mp ok with ⟨active,rfl⟩|⟨_,eq,_⟩
    · simp [read,emit,ll.parse_word (show ll.active x.toNat from active),x.toNat_lt]
    · cases eq
  | some (.copy d n) =>
    obtain ⟨index,j,a,b,c,e,head,len,step,dist,rfl⟩ := bundled.mp ok
    have first (r : Bits) : ll.parse (a++r) = some (257+index,r) := (ll.reading ..).mpr ⟨_,head,rfl⟩
    have second (r : Bits) : readLength index (b++r) = some (n,r) := read_iff.mpr ⟨_,len,rfl⟩
    have third (r : Bits) : dd.parse (c++r) = some (j,r) := (dd.reading ..).mpr ⟨_,step,rfl⟩
    have fourth : Band.parse offsets j (e++tail) = some (d,tail) := by
      obtain ⟨lo,hi,eq,rfl⟩ := (Band.extra_iff distances_valid).mp dist
      exact (Band.parse_iff distances_valid).mpr ⟨lo,hi,eq,rfl⟩
    simp [read,List.append_assoc,first,second,third,fourth,
      show 257+index ≠ 256 by omega,show ¬ 257+index < 256 by omega]

theorem exact (ll dd : Alphabet) : Exact (read ll dd) (Event ll dd) := by
  intro xs i ys
  exact ⟨sound,by rintro ⟨_,ok,rfl⟩;exact consume ok ys⟩

theorem extends_read (hit : readItem ll dd bs = some (i,rest)) :
    read ll dd bs = some (i,rest) := by
  obtain ⟨_,ok,rfl⟩ := (readItem_exact ll dd ..).mp hit
  exact consume (.normal ok) _

end RCompress.Deflate.Variant
