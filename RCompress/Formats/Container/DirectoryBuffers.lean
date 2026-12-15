import RCompress.Formats.Container.DirectoryDebt
import RCompress.Formats.Container.DirectoryChoice
import RCompress.Formats.Container.PacketCredit
import RCompress.Formats.Container.PlacementCursor
import RCompress.Formats.Container.PlacedFrame

namespace RCompress.Container.Stream.Debt

def bytes (rows : List Entry) := (rows.map fun r => r.head.length).sum

def live : Debt → List Entry
  | .prior xs | .due _ _ xs => xs
  | .mismatch => []

def volume (s : Debt) := bytes s.live

theorem entry_size {a : Located} {xs : Bytes} {e : Entry}
    (word : a.chunk.Word xs) (hit : a.entry = some e) :
    3 ≤ e.head.length ∧ e.head.length ≤ xs.length := by
  unfold Located.entry at hit
  split at hit
  next h raw data content =>
    cases hit
    obtain ⟨eq,valid⟩ := Chunk.content_prefix word content
    have := (Header.valid valid).2.2
    have := (Wire.Varint.bound word.1).2.1
    rw [eq]
    simp only [List.length_append]
    omega
  next => contradiction

theorem content {cs : List Chunk} {xs : Bytes} (i : Nat)
    (seq : Wire.ByteGrammar.Sequence Chunk.parser cs xs) :
    let observed := (locate i cs).filterMap Located.entry
    3*observed.length ≤ bytes observed ∧ bytes observed ≤ xs.length := by
  induction seq generalizing i with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | @cons c front cs rest h _ ih =>
    have prior := ih (i+c.size)
    dsimp only at prior ⊢
    rw [locate,List.filterMap_cons,List.length_append]
    cases e : Located.entry ⟨i,c⟩ with
    | none => exact ⟨prior.1,Nat.le_trans prior.2 (Nat.le_add_left ..)⟩
    | some item =>
      have := entry_size (Chunk.parser_iff.mp h) e
      simp only [List.length_cons,bytes,List.map_cons,List.sum_cons] at prior ⊢
      omega

theorem prior_fit {f : Frame} {xs : Bytes} {rows : List Entry}
    (wire : f.WireWord xs) (rev : summary f.entries = prior rows) :
    3*rows.length ≤ bytes rows ∧ bytes rows+5 ≤ xs.length := by
  obtain ⟨_,rfl⟩ := prior_iff.mp rev
  obtain ⟨_,rest,seq,rfl⟩ := wire
  have h := content 5 seq
  simp only [Frame.entries,offsets_eq,bytes,List.map_reverse,List.sum_reverse,List.length_reverse,
    List.length_append,List.length_cons] at h ⊢
  rw [show Frame.signature.length = 4 from rfl]
  omega

end RCompress.Container.Stream.Debt

namespace RCompress.Container.Stream.Debt

theorem rows_cost (xs : List Entry) :
    2*xs.length + bytes xs ≤ (xs.map Placement.rowBytes).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have h := (SelfSize.fits x.ptr).1
    have z := (SelfSize.fits x.head.length).1
    simp only [List.length_cons,bytes,List.map_cons,List.sum_cons] at ih ⊢
    rw [Placement.rowBytes,Placement.fixedBytes]
    omega

theorem inside_word {a : Located} {body : Bytes} {d : Directory} {i : Nat}
    (word : a.chunk.Word body) (hit : a.directory = some (i,d)) :
    2 + 2*d.entries.length + bytes d.entries ≤ a.chunk.payloadSize := by
  have eq : a.chunk.value = .directory d := by
    unfold Located.directory at hit
    split at hit
    next v e => cases hit;exact e
    next => contradiction
  obtain ⟨_,raw,part,length,_⟩ := word
  rw [eq] at part
  have bound := Placement.piece_bound part
  have := (SelfSize.fits d.repeated).1
  have := rows_cost d.entries
  rw [Placement.payload] at bound
  omega

theorem in_frame {f : Frame} {xs : Bytes} {a : Located} {cap : Nat}
    (wire : f.WireWord xs) (admitted : Admitted cap f.chunks) (mem : a ∈ f.entries) :
    a.chunk.payloadSize ≤ cap ∧ 5+a.chunk.size ≤ xs.length := by
  have live : a.chunk ∈ f.chunks := by
    have inList := List.mem_map_of_mem (f := Located.chunk) mem
    rw [Frame.entries,offsets_eq,Placement.Trade.located] at inList
    exact inList
  have bound (l : List Chunk) (ok : a.chunk ∈ l) : a.chunk.size ≤ (l.map Chunk.size).sum := by
    induction l with
    | nil => contradiction
    | cons b bs ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp ok with eq|more
      · rw [eq];exact Nat.le_add_right ..
      · exact Nat.le_trans (ih more) (Nat.le_add_left ..)
  rw [← wire.size_eq]
  exact ⟨admitted _ live,Nat.add_le_add_left (bound _ live) _⟩

end RCompress.Container.Stream.Debt

namespace RCompress.Container.Stream.Debt

theorem pending_fit {f : Frame} {xs : Bytes} {i r cap : Nat} {rows : List Entry}
    (wire : f.WireWord xs) (admitted : Admitted cap f.chunks)
    (pending : summary f.entries = due i r rows) :
    2 + 2*rows.length + bytes rows ≤ cap ∧
    8 + 2*rows.length + bytes rows ≤ xs.length := by
  obtain ⟨d,ds,_,eq⟩ := due_iff.mp pending
  obtain ⟨a,mem,hit⟩ := List.mem_filterMap.mp
    (show (i,d) ∈ f.entries.filterMap Located.directory by simp [ds])
  obtain ⟨_,_,_,word,_,_⟩ := wire.spans mem
  obtain ⟨fits,total⟩ := in_frame wire admitted mem
  have paid := inside_word word hit
  have lo := (Wire.Varint.bound word.1).2.1
  rw [Chunk.size] at total
  rw [eq,List.length_append,bytes,List.map_append,List.sum_append] at paid
  unfold bytes
  omega

theorem resident {f : Frame} {xs : Bytes} {cap : Nat}
    (wire : f.WireWord xs) (admitted : Admitted cap f.chunks) :
    let q := summary f.entries
    q.volume + 5 ≤ xs.length ∧ 2*q.live.length+5 ≤ xs.length := by
  dsimp only
  cases state : summary f.entries with
  | prior rev =>
    have := prior_fit wire state
    simp only [volume,live];omega
  | due i r rows =>
    have := pending_fit wire admitted state
    simp only [volume,live];omega
  | mismatch =>
    have := wire.count
    simp only [volume,live,bytes,List.map_nil,List.sum_nil,List.length_nil]
    omega

end RCompress.Container.Stream.Debt

namespace RCompress.Container.Stream.Debt

def zeroEntry : Entry := ⟨5,[]⟩

def witness : Frame := ⟨4,[⟨[4],4,.directory ⟨0,[zeroEntry]⟩⟩]⟩
def raw : Bytes := Frame.signature ++ [4,4,9,0,5,0]

/-- A syntactically readable directory can promise a zero-byte
    header. It may precede the rows it claims. The eventual file
    need not be semantically valid for a prefix bound to apply. -/
theorem zero_copy :
    Frame.parse raw = some witness ∧
    summary witness.entries = due 5 0 [zeroEntry] ∧
    2 + 2*[zeroEntry].length + bytes [zeroEntry] = 4 ∧
    8 + 2*[zeroEntry].length + bytes [zeroEntry] = raw.length := by
  decide +kernel

end RCompress.Container.Stream.Debt
