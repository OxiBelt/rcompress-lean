import RCompress.Formats.Shared.Bindings

namespace RCompress.Shared
open Wire ByteGrammar

def maxPrefix (large : Bool) := 2^(if large then 62 else 24) - 16

theorem fits_varint (large : Bool) : maxPrefix large < 2^63 := by cases large <;> decide

structure Tables where
  words : List Words := []
  recipes : List Recipes := []
  map : Bindings := Bindings.standard
  deriving BEq, Repr, DecidableEq

namespace Tables

def Valid (t : Tables) :=
  boundedList Words.Valid 64 t.words ∧ boundedList Recipes.Valid 64 t.recipes ∧
  Bindings.Valid t.words.length t.recipes.length t.map

def put (t : Tables) :=
  putList Words.put t.words ++ (putList Recipes.put t.recipes ++
    Bindings.put t.words.length t.recipes.length t.map)

def parser : ByteGrammar Tables := do
  let ws ← counted Words.parser 64
  let ts ← counted Recipes.parser 64
  let bs ← Bindings.parser ws.length ts.length
  return ⟨ws,ts,bs⟩

theorem canonical : Canonical parser Valid put := by
  intro t xs
  have words := Words.canonical.count (by decide : 64 < 256)
  have ops := Recipes.canonical.count (by decide : 64 < 256)
  constructor
  · rintro ⟨w,_,_,wOk,⟨r,_,_,rOk,bind,rfl⟩,rfl⟩
    obtain ⟨a,rfl⟩ := (words ..).mp wOk
    obtain ⟨b,rfl⟩ := (ops ..).mp rOk
    obtain ⟨m,h,rfl⟩ := bind_pure.mp bind
    obtain ⟨c,rfl⟩ := (Bindings.canonical w.length r.length ..).mp h
    exact ⟨⟨a,b,c⟩,rfl⟩
  · rintro ⟨⟨a,b,c⟩,rfl⟩
    exact ⟨_,_,_,(words ..).mpr ⟨a,rfl⟩,⟨_,_,_,(ops ..).mpr ⟨b,rfl⟩,
      bind_pure.mpr ⟨_,(Bindings.canonical _ _ ..).mpr ⟨c,rfl⟩,rfl⟩,rfl⟩,rfl⟩

theorem empty_valid : Valid {} :=
  ⟨⟨by decide,by simp⟩,⟨by decide,by simp⟩,rfl⟩

end Tables

structure File where
  lz : Bytes
  tables : Tables := {}
  deriving BEq, Repr, DecidableEq

namespace File

def Valid (large : Bool) (file : File) := file.lz.length ≤ maxPrefix large ∧ file.tables.Valid

def signature : Bytes := [0x91,0]

def writeWith (file : File) (lengthField : Bytes) :=
  signature ++ (lengthField ++ (file.lz ++ file.tables.put))

def put (file : File) := file.writeWith (Varint.put file.lz.length)

def WireWord (large : Bool) (file : File) (bs : Bytes) :=
  file.Valid large ∧ ∃ raw, Varint.Spells file.lz.length raw ∧ raw.length ≤ 9 ∧ bs = file.writeWith raw

def parser (large : Bool) : ByteGrammar File := do
  let _ ← magic signature
  let n ← Varint.field
  if n ≤ maxPrefix large then
    let lz ← take n
    let map ← Tables.parser
    return ⟨lz,map⟩
  else reject

def read (large : Bool) := (parser large).all

variable {d : File} {large : Bool} {bs : Bytes}

theorem parser_iff : (parser large).accepts d bs ↔ WireWord large d bs := by
  constructor
  · rintro ⟨⟨⟩,a,_,tag,⟨n,b,_,var,more,rfl⟩,rfl⟩
    obtain rfl := tag_iff.mp tag
    dsimp only at more
    split at more
    next limit =>
      obtain ⟨lz,_,_,⟨rfl,rfl⟩,rest,rfl⟩ := more
      obtain ⟨t,ok,rfl⟩ := bind_pure.mp rest
      obtain ⟨valid,rfl⟩ := (Tables.canonical ..).mp ok
      exact ⟨⟨limit,valid⟩,_,var.1,var.2,rfl⟩
    next => contradiction
  · rintro ⟨⟨limit,valid⟩,raw,spelled,len,rfl⟩
    have var : Varint.field.accepts d.lz.length raw := ⟨spelled,len⟩
    refine ⟨_,_,_,magic_accept _,⟨_,_,_,var,?_,rfl⟩,rfl⟩
    simp only [limit,↓reduceIte]
    exact ⟨_,_,_,put_bytes _,bind_pure.mpr ⟨_,(Tables.canonical ..).mpr ⟨valid,rfl⟩,rfl⟩,rfl⟩

theorem read_iff : read large bs = some d ↔ WireWord large d bs := by
  rw [read,all_iff,parser_iff]

theorem roundtrip (ok : d.Valid large) : read large d.put = some d := by
  have h := Varint.accepts_put (Nat.lt_of_le_of_lt ok.1 (fits_varint large))
  exact read_iff.mpr ⟨ok,_,h.1,h.2,rfl⟩

theorem minimal (ok : WireWord large d bs) : d.put.length ≤ bs.length := by
  obtain ⟨_,_,spelled,_,rfl⟩ := ok
  have := Varint.shortest spelled
  simp only [put,writeWith,List.length_append]
  omega

theorem prefix_only {xs : Bytes} (le : xs.length ≤ maxPrefix large) :
    read large (put {lz := xs}) = some {lz := xs} :=
  roundtrip ⟨le,Tables.empty_valid⟩

end File
end RCompress.Shared
