import RCompress.Algorithms.CopyMenu
import RCompress.Cost.PhrasePrice

namespace RCompress.Brotli.Encode
open Wire

def explicitEnds := copies.map Band.base
def implicitEnds := explicitEnds.filter (fun n => Band.find n copies < 16)

def tailPacket (xs : Bytes) (hide : Bool) (k : Nat) : Packet := ⟨xs,k,hide,none⟩

def tailMenu (xs : Bytes) :=
  explicitEnds.map (tailPacket xs false) ++
  if Band.find xs.length inserts < 8 then implicitEnds.map (tailPacket xs true) else []

def options (mode : Config) (r : Recent) : Phrase → List Packet
  | .tail xs => tailMenu xs
  | .back xs d n => copyMenu mode r xs d n

variable {w n : Nat} {r t : Recent} {q : Packet} {xs : Bytes} {mode : Config} {part : Phrase}

theorem forty (xs : Bytes) : (tailMenu xs).length ≤ 40 := by
  have bound : explicitEnds.length = 24 ∧ implicitEnds.length = 16 := by decide +kernel
  unfold tailMenu
  split <;> simp only [List.length_append,List.length_map,List.length_nil] <;> omega

theorem terminal_max : (tailMenu []).length = 40 := by decide +kernel

theorem representative (low : 2 ≤ n) (hi : n < 16779334) :
    ∃ m ∈ explicitEnds, Band.find m copies = Band.find n copies ∧
      (Band.tailBits copies m).length = (Band.tailBits copies n).length := by
  obtain ⟨b,atIndex,le,cap,_⟩ := Band.locate copies_ok low hi
  obtain ⟨_,_,eq⟩ := Band.locate_back copies_ok atIndex (Nat.le_refl _) (Nat.le_trans le cap)
  exact ⟨_,List.mem_map.mpr ⟨b,List.mem_of_getElem? atIndex,rfl⟩,eq,by
    simp only [Band.tailBits,Band.selected,eq,low_length]⟩

theorem terminal (hi : xs.length ≤ 16777216) (p : Distances)
    (hit : q ∈ tailMenu xs) : Spells p r (.tail xs) q r := by
  have bound : ∀ k ∈ explicitEnds, 2 ≤ k ∧ k < 16779334 := by decide +kernel
  rcases List.mem_append.mp hit with normal|skip
  · obtain ⟨m,inRange,rfl⟩ := List.mem_map.mp normal
    have := bound m inRange
    exact .tail (by simp [Command.Valid];omega)
  · split at skip
    next fits =>
      obtain ⟨m,subset,rfl⟩ := List.mem_map.mp skip
      obtain ⟨inside,small⟩ := List.mem_filter.mp subset
      have := bound m inside
      exact .tail (by simp [Command.Valid,fits,of_decide_eq_true small];omega)
    next => contradiction

theorem option_sound (width : legal w) (fit : Feasible w part)
    (hit : q ∈ options mode r part) : Spells mode.params r part q (following r part q) := by
  cases part with
  | tail xs => exact terminal fit.2 _ hit
  | back => exact (copy_exact width fit).mp hit

/-- For terminal alternatives only the tag and extra-bit count
    matter. The ignored value can always be replaced by a band base. -/
structure Equivalent (p : Distances) (x y : Packet) : Prop where
  literals : x.literals = y.literals
  tag : x.tag = y.tag
  distance : x.distance = y.distance
  extra : extras p x = extras p y

theorem identical (p : Distances) (q : Packet) : Equivalent p q q := ⟨rfl,rfl,rfl,rfl⟩

theorem option_cover (width : legal w) (fit : Feasible w part)
    (ok : Spells mode.params r part q t) :
    ∃ z ∈ options mode r part, t = following r part z ∧ Equivalent mode.params z q := by
  cases ok with
  | @back xs d n hide i valid legal skip =>
    have found : Spells mode.params r (.back xs d n)
        ⟨xs,n,hide,some i⟩ (following r (.back xs d n) ⟨xs,n,hide,some i⟩) :=
      .back valid legal skip
    exact ⟨_,(copy_exact width fit).mpr found,rfl,identical ..⟩
  | @tail xs n hide valid =>
    obtain ⟨m,inside,eq,cost⟩ := representative valid.2.1 valid.2.2.1
    refine ⟨tailPacket xs hide m,?_,rfl,⟨rfl,?_,?_,?_⟩⟩
    · cases hide with
      | false => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,inside,rfl⟩)
      | true =>
        obtain ⟨lo,hi⟩ := valid.2.2.2 rfl
        rw [options,tailMenu,ite_eq_left lo]
        exact List.mem_append_right _ (List.mem_map.mpr
          ⟨_,List.mem_filter.mpr ⟨inside,decide_eq_true (by omega)⟩,rfl⟩)
    · simp [Packet.tag,Packet.command,tagOf,tailPacket,eq]
    · rfl
    · cases hide <;> simp [extras,Packet.command,tailPacket,tailOf,cost,Packet.distance]

end RCompress.Brotli.Encode
