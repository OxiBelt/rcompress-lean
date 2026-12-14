import RCompress.Formats.Zstd.CompactFields
import RCompress.Formats.Zstd.GridCeiling

namespace RCompress.Zstd.Retarget

structure Request where
  need : Nat
  cap : Nat
  count : Nat
  dict : Nat
  checksum : Bool
  deriving Repr, DecidableEq

def wd (q : Request) (f : Form) :=
  if f.single then 0 else Grid.ceiling q.need

def target (q : Request) (f : Form) :=
  if f.single then q.count else windowSize (Grid.ceiling q.need)

def encode (q : Request) (f : Form) : RawHeader :=
  ⟨⟨idTag q.dict,q.checksum,false,f.single,sizeTag f q.count⟩,wd q f,q.dict,field f q.count⟩

/-- Includes both values of the decoder-ignored bit in the competition.
    Every emitted candidate clears it. -/
def Offers (q : Request) (f : Form) (r : RawHeader) :=
  r.Valid ∧ r.desc.single = f.single ∧ r.meaning.content = f.content q.count ∧
  r.meaning.dictionary = q.dict ∧ r.meaning.checksum = q.checksum ∧
  q.need ≤ r.meaning.window ∧ r.meaning.window ≤ q.cap

def Feasible (q : Request) (f : Form) :=
  q.dict < 2^32 ∧ (f = .unknown ∨ q.count < 2^64) ∧
  (f.single = true ∨ Grid.ceiling q.need < 256) ∧
  q.need ≤ target q f ∧ target q f ≤ q.cap

instance (q : Request) (f : Form) : Decidable (Feasible q f) := by
  unfold Feasible; infer_instance

variable {q : Request} {f : Form} {r : RawHeader}

theorem window {r : RawHeader} (single : r.desc.single = f.single)
    (content : r.meaning.content = f.content q.count) :
    r.meaning.window = if f.single then q.count else windowSize r.wd := by
  cases f with
  | unknown | counted => simp [RawHeader.meaning,single,Form.single]
  | segment =>
    simp only [RawHeader.meaning,single,Form.single,Form.content] at content ⊢
    split at content
    next => contradiction
    next => simpa using content

theorem encode_window (cap : f = .unknown ∨ q.count < 2^64) :
    (encode q f).meaning.window = target q f := by
  have content : (encode q f).meaning.content = f.content q.count := (size_valid cap).2.2
  rw [window (f := f) rfl content]
  unfold encode target wd
  split <;> simp_all

theorem sound (yes : Feasible q f) : Offers q f (encode q f) := by
  obtain ⟨id,cap,byte,low,high⟩ := yes
  obtain ⟨a,b⟩ := dictionary id
  obtain ⟨u,v,c⟩ := size_valid cap
  have content : (encode q f).meaning.content = f.content q.count := c
  have win := encode_window (q := q) cap
  have valid : (encode q f).wd < 2^(8*(encode q f).desc.windowBytes) := by
    change (if f.single then 0 else Grid.ceiling q.need) <
      2^(8 * (if f.single then 0 else 1 : Nat))
    cases h : f.single <;> simp [h] at byte ⊢
    exact byte
  exact ⟨⟨⟨a,u⟩,valid,b,v⟩,rfl,content,rfl,rfl,by rwa [win],by rwa [win]⟩

theorem total (r : RawHeader) :
    r.bytes.length = 5 + r.desc.windowBytes + r.desc.dictBytes + r.desc.sizeBytes := by
  simp only [RawHeader.bytes,List.length_append,Wire.little_length,show magic.length = 4 by rfl]

theorem optimum (candidate : Offers q f r) :
    Feasible q f ∧ (encode q f).bytes.length ≤ r.bytes.length ∧
      target q f ≤ r.meaning.window := by
  obtain ⟨⟨tags,byte,d,s⟩,single,content,id,_,lo,hi⟩ := candidate
  change r.dict = q.dict at id
  rw [id] at d
  obtain ⟨dictCap,idLe⟩ := id_minimum tags.1 d
  have fits : r.size < 2^(8*sizeWidth f r.desc.content) := by
    unfold Descriptor.sizeBytes at s
    rw [single] at s
    exact s
  have actual : disclosure f r.desc.content r.size = f.content q.count := by
    unfold RawHeader.meaning at content
    simp only [Descriptor.sizeBytes,single] at content
    exact content
  obtain ⟨cap,sizeLe⟩ := size_minimum tags.2 fits actual
  have width : sizeWidth f r.desc.content = r.desc.sizeBytes := by
    simp [sizeWidth,Descriptor.sizeBytes,single]
  rw [width] at sizeLe
  have lengths : (encode q f).bytes.length ≤ r.bytes.length := by
    rw [total,total]
    have equal : (encode q f).desc.windowBytes = r.desc.windowBytes := by
      simp [encode,Descriptor.windowBytes,single]; rfl
    rw [equal]
    exact Nat.add_le_add (Nat.add_le_add_left idLe _) sizeLe
  have eq := window single content
  have win : (f.single = true ∨ Grid.ceiling q.need < 256) ∧
      q.need ≤ target q f ∧ target q f ≤ r.meaning.window := by
    simp only [target]
    cases code : f.single <;> simp only [code,Bool.false_eq_true,↓reduceIte] at eq ⊢
    · have le : Grid.ceiling q.need ≤ r.wd := Grid.adjoint.mpr (by omega)
      have small : r.wd < 256 := by simpa [Descriptor.windowBytes,single,code] using byte
      exact ⟨.inr (by omega),Grid.enough _,by rw [eq]; exact Grid.monotone le⟩
    · exact ⟨.inl trivial,by omega,by omega⟩
  exact ⟨⟨dictCap,cap,win.1,win.2.1,Nat.le_trans win.2.2 hi⟩,lengths,win.2.2⟩

end RCompress.Zstd.Retarget
