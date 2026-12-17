import RCompress.Formats.Container.Profiles.FlagInvolution

namespace RCompress.Container.Profiles

/-- Toggle the fifth byte if present. Validation is a separate step. -/
def convert : Bytes → Bytes
  | a::b::c::d::flags::xs => a::b::c::d::toggle flags::xs
  | xs => xs

def change (f : Frame) : Frame := {f with flags := toggle f.flags}

theorem twice (xs : Bytes) : convert (convert xs) = xs := by
  rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨flag,tail⟩⟩⟩⟩⟩ <;> try rfl
  simp [convert,(toggleFacts flag).1]

theorem sizes (xs : Bytes) :
    (convert xs).length = xs.length ∧ (convert xs).take 4 = xs.take 4 ∧
    (convert xs).drop 5 = xs.drop 5 := by
  rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨flag,tail⟩⟩⟩⟩⟩ <;> exact ⟨rfl,rfl,rfl⟩

theorem again (f : Frame) : change (change f) = f := by
  simp [change,(toggleFacts f.flags).1]

variable {f : Frame} {xs : Bytes}

theorem converted (ok : f.WireWord xs) : (change f).WireWord (convert xs) := by
  obtain ⟨low,rest,body,rfl⟩ := ok
  exact ⟨(toggleFacts _).2.2.1.trans low,rest,body,rfl⟩

theorem syntaxIff : (change f).WireWord (convert xs) ↔ f.WireWord xs := by
  refine ⟨fun ok => ?_,converted⟩
  simpa only [again,twice] using converted ok

theorem parseEq (xs : Bytes) : Frame.parse (convert xs) = (Frame.parse xs).map change := by
  apply Option.ext
  intro f
  rw [Frame.parse_iff,Option.map_eq_some_iff]
  constructor
  · intro hit
    exact ⟨change f,Frame.parse_iff.mpr (by simpa [twice] using converted hit),again f⟩
  · rintro ⟨g,got,rfl⟩
    exact converted (Frame.parse_iff.mp got)

theorem unchangedPositions (f : Frame) :
    (change f).entries = f.entries ∧ (change f).size = f.size := ⟨rfl,rfl⟩

end RCompress.Container.Profiles
