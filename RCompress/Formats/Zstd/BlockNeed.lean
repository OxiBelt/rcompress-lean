import RCompress.Formats.Zstd.NeedTransfer
import RCompress.Formats.Zstd.NeedSweep

/-!
Window retargeting for material that has already passed validation.
The projection deliberately erases the literal tree and its payload.
It is *not* a validator. See the source premise of single and chain.
-/
namespace RCompress.Zstd.Projection

structure State where
  repeats : Repeats
  tables : Option Seq.Tables

def view (s : Tracks) : State := ⟨s.repeats,s.tables⟩

structure Result where
  need : Need
  count : Nat
  next : State

/-- Read at most five header bytes and jump over the literal payload.
    On lists this drop traverses the skipped spine. -/
def skipPool (xs : Bytes) : Option (Nat × Bytes) := do
  let (head,data) ← Literals.readHeader xs
  return (head.size,data.drop head.packed)

variable {a pool z : Bytes} {tree book : Option Huffman.Book}

theorem skip_exact (good : Literals.Section tree pool book a) :
    skipPool (a ++ z) = some (pool.length,z) := by
  cases good with
  | @block h header data _ _ hdr len ok =>
    have read := (Literals.header_iff (xs := header ++ (data ++ z)) (tail := data ++ z)).mpr
      ⟨_,hdr,rfl⟩
    simp [skipPool,List.append_assoc,read,← len,ok.length]

def one (s : State) (p : Nat) (b : Block) : Option Result := do
  if b.kind = 2 then
    let (m,body) ← skipPool b.payload
    let (qs,tables) ← Seq.readSection s.tables body
    let a ← Footprint.scan p s.repeats m qs
    return ⟨(.fixed a.count : Need).join a.need,a.count,⟨a.last,tables⟩⟩
  else return ⟨.fixed b.size,b.size,s⟩

variable {c d : Context} {h out : Bytes} {b : Block} {s t : Tracks} {x : Result}

def Correct (c : Context) (out : Bytes) (t : Tracks) (x : Result) : Prop :=
  x.need.Close ∧ x.need.fits c ∧ x.count = out.length ∧ x.next = view t

theorem single (run : Part c s h b out t) :
    ∃ x, one (view s) h.length b = some x ∧ Correct c out t x ∧
      ∀ d, x.need.fits d → x.need.agrees c d → Part d s h b out t := by
  cases run with
  | raw ok le =>
    have sz : out.length = b.size := by cases ok <;> simp
    have kind : b.kind ≠ 2 := by cases ok <;> simp
    unfold blockLimit at le
    refine ⟨⟨.fixed b.size,b.size,view s⟩,by simp [one,kind],?_,?_⟩
    · exact ⟨Need.close_fixed _,Need.fixed_fits.mpr (by omega),sz.symm,rfl⟩
    · intro d fit _
      have := Need.fixed_fits.mp fit
      exact .raw ok (by unfold blockLimit; omega)
  | @coded a z pool book qs tables out r kind eq lit codes run le =>
    obtain ⟨f,found,ok,len,last⟩ := Footprint.of_execution run
    unfold blockLimit at le
    refine ⟨⟨(Need.fixed f.count).join f.need,f.count,⟨f.last,tables⟩⟩,?_,?_,?_⟩
    · simp [one,view,kind,eq,skip_exact lit,Seq.section_exact.mpr codes,Footprint.scan_eq,found]
    · exact ⟨(Need.close_fixed _).join (Footprint.properties found).1,
        Need.join_fits.mpr ⟨Need.fixed_fits.mpr (by omega),ok⟩,len,by simp [view,last]⟩
    · intro d fit same
      obtain ⟨limit,admit⟩ := Need.join_fits.mp fit
      have := Need.fixed_fits.mp limit
      exact .coded kind eq lit codes (Footprint.transfer found run admit
        (Need.agrees_join same).2) (by unfold blockLimit; omega)

end RCompress.Zstd.Projection
