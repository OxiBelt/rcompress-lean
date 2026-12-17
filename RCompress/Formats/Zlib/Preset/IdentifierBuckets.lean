import RCompress.Formats.Zlib.Preset.CachedPayload

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

abbrev Resolver := Nat → List Image

def bucket (ds : List Bytes) (id : Nat) := ds.filter (fun d => Adler.digest d == id)

def frozen (ds : List Bytes) := ds.map freeze

def select (sources : List Image) : Resolver :=
  fun id => sources.filter (fun d => d.identifier.toNat == id)

def Represents (ds : List Bytes) (db : Resolver) :=
  ∀ id, db id = frozen (bucket ds id)

variable {d : Bytes} {ds : List Bytes} {id : Nat} {a : Image} {db : Resolver}

theorem membership : d ∈ bucket ds id ↔ d ∈ ds ∧ Adler.digest d = id := by
  simp [bucket]

theorem compatible (ds : List Bytes) : Represents ds (select (frozen ds)) := by
  intro i
  simp [select,frozen,bucket,List.filter_map,Function.comp_def,identifier]

theorem selected (ok : Represents ds db) :
    a ∈ db id ↔ ∃ d ∈ ds, Adler.digest d = id ∧ a = freeze d := by
  rw [ok id,frozen,List.mem_map]
  simp only [membership]
  grind

theorem included (ok : Represents ds db) (hit : a ∈ db id) :
    a.identifier.toNat = id ∧ a.recent.length ≤ 32768 := by
  obtain ⟨x,_,key,rfl⟩ := (selected ok).mp hit
  rw [identifier,key,charged]
  exact ⟨rfl,Nat.min_le_left ..⟩

theorem missing (ok : Represents ds db) : db id = [] ↔ ∀ d ∈ ds, Adler.digest d ≠ id := by
  constructor
  · intro empty d h eq
    have hit := (selected ok (a := freeze d)).mpr ⟨d,h,eq,rfl⟩
    simp [empty] at hit
  · intro none
    cases h : db id with
    | nil => rfl
    | cons a xs =>
      have hit : a ∈ db id := by rw [h];exact List.mem_cons_self
      obtain ⟨d,m,eq,_⟩ := (selected ok).mp hit
      exact (none d m eq).elim

end Catalogue

end RCompress.Zlib.Preset
