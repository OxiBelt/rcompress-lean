import RCompress.Formats.Zstd.WireNeed

/-!
The independent path for untrusted compressed blocks. Decode the
literal streams to validate their exact ends. Skip match expansion,
rolling history, RLE block replication and output hashing.
-/
namespace RCompress.Zstd.Inspect

structure Count where
  need : Need
  count : Nat
  next : Tracks

def Count.erase (x : Count) : Projection.Result := ⟨x.need,x.count,Projection.view x.next⟩

def plain (b : Block) := (b.kind = 0 ∧ b.payload.length = b.size) ∨
  (b.kind = 1 ∧ b.payload.length = 1)

instance (b : Block) : Decidable (plain b) := by unfold plain; infer_instance

def one (s : Tracks) (p : Nat) (b : Block) : Option Count := do
  if b.kind = 2 then
    let (pool,book,body) ← Literals.read s.tree 131072 b.payload
    let (qs,tables) ← Seq.readSection s.tables body
    let a ← Footprint.scan p s.repeats pool.length qs
    if a.count ≤ 131072 then
      return ⟨(Need.fixed a.count).join a.need,a.count,⟨a.last,book,tables⟩⟩
    else none
  else if plain b ∧ b.size ≤ 131072 then
    return ⟨.fixed b.size,b.size,s⟩
  else none

variable {c : Context} {h out : Bytes} {s t : Tracks} {b : Block} {x : Count}

theorem plain_iff : plain b ↔ ∃ a, Plain b a ∧ a.length = b.size := by
  obtain ⟨last,k,n,data⟩ := b
  simp only [plain]
  constructor
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,one⟩)
    · exact ⟨_,.raw ..,rfl⟩
    · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp one
      exact ⟨_,.rle ..,List.length_replicate⟩
  · rintro ⟨a,e,_⟩
    cases e <;> simp

theorem of_part (ok : Part c s h b out t) :
    ∃ x, one s h.length b = some x ∧ x.need.fits c ∧ x.count = out.length ∧ x.next = t := by
  cases ok with
  | raw raw le =>
    have size : out.length = b.size := by cases raw <;> simp
    have kind : b.kind ≠ 2 := by cases raw <;> simp
    have shape := plain_iff.mpr ⟨out,raw,size⟩
    unfold blockLimit at le
    exact ⟨⟨.fixed b.size,b.size,s⟩,by simp [one,kind,shape,show b.size ≤ 131072 by omega],
      Need.fixed_fits.mpr (by omega),size.symm,rfl⟩
  | @coded a z pool book qs tables out r kind eq lit seqs run le =>
    obtain ⟨f,got,ok,len,last⟩ := Footprint.of_execution run
    unfold blockLimit at le
    have room : pool.length ≤ 131072 := by have := run.account; omega
    have read := (Literals.exact_read (xs := b.payload) (tail := z)).mpr ⟨room,a,lit,eq⟩
    have cap : f.count ≤ 131072 := by omega
    refine ⟨⟨(Need.fixed f.count).join f.need,f.count,⟨f.last,book,tables⟩⟩,
      ?_,Need.join_fits.mpr ⟨Need.fixed_fits.mpr (by omega),ok⟩,len,by simp [last]⟩
    simp [one,kind,read,Seq.section_exact.mpr seqs,Footprint.scan_eq,got,cap]

theorem part_exists (got : one s h.length b = some x) (ok : x.need.fits c) :
    ∃ out, Part c s h b out x.next ∧ out.length = x.count := by
  unfold one at got
  split at got
  next kind =>
    obtain ⟨⟨pool,book,z⟩,lit,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨qs,tables⟩,codes,next⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨a,found,last⟩ := Option.bind_eq_some_iff.mp next
    split at last
    next cap =>
      cases last
      obtain ⟨_,_,sectionEq,eq⟩ := Literals.exact_read.mp lit
      obtain ⟨le,admit⟩ := Need.join_fits.mp ok
      rw [Footprint.scan_eq] at found
      obtain ⟨out,exec,len⟩ := Footprint.realize found admit
      have := Need.fixed_fits.mp le
      exact ⟨_,.coded kind eq sectionEq (Seq.section_exact.mp codes) exec
        (by unfold blockLimit; omega),len⟩
    next => contradiction
  next =>
    split at got
    next valid =>
      cases got
      obtain ⟨out,sem,len⟩ := plain_iff.mp valid.1
      have := Need.fixed_fits.mp ok
      exact ⟨out,.raw sem (by unfold blockLimit; omega),len⟩
    next => contradiction

end RCompress.Zstd.Inspect
