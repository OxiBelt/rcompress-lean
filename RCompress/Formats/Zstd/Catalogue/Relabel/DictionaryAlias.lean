import RCompress.Formats.Zstd.Dict.DictFormat

namespace RCompress.Zstd.Catalogue.Relabel

open Dict Wire

/-- Replace the little-endian ID of a validated formatted dictionary.
    The two fixed fields occupy eight bytes together. -/
def reissue (id : Nat) (xs : Bytes) :=
  little 4 0xec30a437 ++ little 4 id ++ xs.drop 8

theorem splice (c : Content) (s : Spelling) (id : Nat) :
    reissue id (c.emit s) = ({c with id} : Content).emit s := by
  have drop (a b : Nat) (x : Bytes) :
      (little 4 a ++ (little 4 b ++ x)).drop 8 = x := by
    rw [show 8 = (little 4 a).length + (little 4 b).length by simp,
        ← List.drop_drop,List.drop_left,List.drop_left]
  simp only [reissue,Content.emit,List.append_assoc,drop]

theorem dictionaryEffect {r : WindowRule} {a : Dictionary} {xs : Bytes} {id : Nat}
    (ok : Formatted r a xs) (pos : 0 < id) (lim : id < 2^32) :
    Formatted r {a with id} (reissue id xs) ∧
      (reissue id xs).length = xs.length ∧ (reissue id xs).drop 8 = xs.drop 8 := by
  obtain ⟨c,s,t,tables,valid,rfl,rfl⟩ := Dict.complete.mp ok
  have fit : ({c with id} : Content).admissible r s.size :=
    ⟨⟨pos,lim,valid.1.2.2⟩,valid.2⟩
  refine ⟨?_,?_,?_⟩
  · rw [splice]
    exact Dict.pack tables fit
  · rw [splice,Dict.length,Dict.length];rfl
  · have len : (little 4 0xec30a437 ++ little 4 id).length = 8 := by simp
    have drop (pre post : Bytes) (n : Nat) (eq : pre.length = n) :
        (pre++post).drop n = post := by rw [← eq,List.drop_left]
    exact drop _ _ _ len

theorem newSource {r : WindowRule} {a : Dictionary} {xs : Bytes} {id : Nat}
    (ok : readDictionary r xs = some a) (pos : 0 < id) (lim : id < 2^32) :
    readDictionary r (reissue id xs) = some {a with id} :=
  dictionary_iff.mpr (dictionaryEffect (dictionary_iff.mp ok) pos lim).1

end RCompress.Zstd.Catalogue.Relabel
