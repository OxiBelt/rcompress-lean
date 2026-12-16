import RCompress.Formats.Brotli.Reference.ActualFiles

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

namespace Peak

def identityTable : Recipes := ⟨[],[⟨0,0,0⟩],[]⟩
def config : Shared.Tables := ⟨[],[identityTable],⟨[⟨0,0⟩],none⟩⟩
def file (xs : Bytes) : Shared.File := ⟨xs,config⟩
def output (s : Standard) := s.dict.words.fetch 24 16
def last : Bytes := [17,74,92,0,64,128,0,8,98,2,188,8,0,0,0,0,0,0,0]

theorem valid : config.Valid := by
  simp [config,Shared.Tables.Valid,ByteGrammar.boundedList,Recipes.Valid,identityTable,
    Affixes.Valid,Recipes.refs,Bindings.Valid,Bindings.present,Bindings.legal]
  decide +kernel

theorem live (s : Standard) : (output s).length = 24 :=
  WordList.length s.valid (by change 16 < population depths 24;decide +kernel)

theorem baseWord (w : WordList) {n i : Nat} (fit : i < population w.depths n) :
    (Dictionary.mk w identityTable.expand).Ref n i (w.fetch n i) := by
  have ref : identityTable.expand[0]? = some (⟨[],.identity,[]⟩ : Transform) := rfl
  have h := Dictionary.Ref.word (d := ⟨w,identityTable.expand⟩)
    (index := i) (n := n) (rank := 0) fit ref
  rw [WordList.slice]
  simpa only [Nat.mul_zero,Nat.add_zero,Transform.run,Action.run,List.nil_append,
    List.append_nil] using h

theorem action (s : Standard) {xs : Bytes} (le : xs.length ≤ maxPrefix true) :
    SourceHit s true (file xs) 24 16 (output s) := by
  let d : Dictionary := ⟨s.dict.words,identityTable.expand⟩
  refine ⟨⟨le,valid⟩,by decide,by decide,[d],rfl,.first ?_⟩
  have pop : 16 < population s.dict.words.depths 24 := by change 16 < population depths 24;decide +kernel
  exact baseWord s.dict.words pop

theorem message (s : Standard) {xs : Bytes} (endAt : xs.length = maxPrefix true) :
    encode (file xs) 24 16 (output s).length = last ∧ last.length = 19 ∧
    Shared.decompress s true (file xs).put 24 last = some (output s) := by
  have wire : encode (file xs) 24 16 (output s).length = last := by
    rw [encode,address,live,show (file xs).lz.length = maxPrefix true from endAt]
    decide +kernel
  have delivered := roundtrip (action s (Nat.le_of_eq endAt)) (by rw [live];decide)
    (show (output s).length ≤ 24 from Nat.le_of_eq (live s))
  rw [wire] at delivered
  exact ⟨wire,rfl,delivered⟩

/-- Existence is symbolic. Do not evaluate a dictionary prefix of this size. -/
theorem attained (s : Standard) :
    ∃ f : Shared.File, SourceHit s true f 24 16 (output s) ∧
      (encode f 24 16 (output s).length).length = 19 := by
  let xs : Bytes := List.replicate (maxPrefix true) 0
  have e : xs.length = maxPrefix true := List.length_replicate
  refine ⟨file xs,action s (Nat.le_of_eq e),?_⟩
  rw [(message s e).1];rfl

end Peak

end Boundary

end RCompress.Brotli.Singleton
