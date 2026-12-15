import RCompress.Formats.Container.SafeFrontier
import RCompress.Algorithms.SharedEncode
import RCompress.Formats.Container.Roundtrip

namespace RCompress.Container.Transport.Alias
open Placement

def first : Bytes := [65,66]
def second : Bytes := [67,68]
def dict (bs : Bytes) : Shared.File := ⟨bs,{}⟩
def body : Bytes := Shared.encode #[67,68] 2 2

def hidden : Flags := ⟨true,none⟩
def publicFlags : Flags := ⟨false,none⟩
def sourceHeader : Header := ⟨.data .whole hidden,.raw⟩
def pointer : Ref := ⟨false,.resource 30⟩
def useHeader : Header := ⟨.data .whole publicFlags,.shared 2 [pointer]⟩
def pieces := [Piece.item sourceHeader first,.padding 18,
  Piece.item sourceHeader second,Piece.item useHeader body]

def front : Split := ⟨[],pieces⟩
def back : Split := ⟨pieces,[]⟩

theorem sample : body = [34,0,0,0,4,64,0,18,80] := by decide +kernel

theorem stream (s : Brotli.Standard) {bs : Bytes} (which : bs = first ∨ bs = second) :
    Brotli.Stream s.context ((dict bs).compile s) true body bs := by
  have size : 2 ≤ ((dict bs).compile s).lz.size := by change 2 ≤ bs.toArray.size;rcases which with rfl|rfl <;> decide
  have word := Shared.stream_spec s.context ((dict bs).compile s) (d := 2) (n := 2)
    (by decide) size (by decide) (by decide) (by decide)
  have out : LZ.periodic ((dict bs).compile s).lz.toList 2 2 = bs := by
    change LZ.periodic bs.toArray.toList 2 2 = bs
    rcases which with rfl|rfl <;> decide +kernel
  rw [out] at word
  have eq : Shared.encode ((dict bs).compile s).lz 2 2 = body := by
    simp [Shared.encode,Shared.Fused.portable,body]
  rw [eq] at word;exact word

end RCompress.Container.Transport.Alias

namespace RCompress.Container.Transport.Alias
open Placement

def position (early : Bool) := if early then front else back
def index (early : Bool) := Placement.shifted (position early).template 25

theorem values (early : Bool) :
    let u := position early
    u.allowed = true ∧ Activation.frame (staticPart u.template) = 25 ∧
    Placement.valid (index early) ∧ span (index early) = 25 ∧
    u.pos = (if early then 5 else 53) := by
  simp only [index,position,front,back,pieces,sample]
  cases early <;> decide +kernel

theorem plain (early : Bool) : (position early).Plain := by
  have source : ∀ v ∈ pieces, Chunk.Writable v := by
    have a : sourceHeader.Valid :=
      ⟨by simp [sourceHeader,Kind.Valid,hidden,Flags.Valid,Part.hidden],trivial⟩
    have b : useHeader.Valid := by
      refine ⟨by simp [useHeader,Kind.Valid,publicFlags,Flags.Valid],?_,?_,?_⟩
      · decide
      · decide
      · intro r h;rw [List.mem_singleton.mp h];change 30 < 2^63;decide
    simp only [pieces,List.forall_mem_cons]
    exact ⟨⟨Piece.item_valid a _,by decide +kernel⟩,⟨trivial,by decide⟩,
      ⟨Piece.item_valid a _,by decide +kernel⟩,⟨Piece.item_valid b _,by decide +kernel⟩,by simp⟩
  refine ⟨?_,?_⟩
  · have join : (position early).front++(position early).back = pieces := by
      cases early <;> rfl
    rw [join];exact source
  · cases early <;> decide +kernel

end RCompress.Container.Transport.Alias

namespace RCompress.Container.Transport.Alias
open Placement

def wire (p : Profile) (early : Bool) := (position early).bytes p (index early)

theorem picked (early : Bool) : (position early).pick = some (index early) := by
  obtain ⟨_,base,valid,len,_⟩ := values early
  let s := position early
  let t := s.template
  have lo := (Activation.range Activation.frame_mono (staticPart t) (events t)).1
  have hi := no_smaller (t := t) (y := 25) ((Placement.valid_iff.mp valid).1)
    (by rw [target,span_eq];exact Nat.le_of_eq len)
  have eq : solve t = 25 := Nat.le_antisymm hi (base ▸ lo)
  rw [Split.pick,Streams.choices (position early).ordered,Placement.chosen]
  exact ⟨Placement.valid_iff.mp valid,by change _ = Placement.shifted t (solve t);rw [eq];rfl⟩

theorem file (p : Profile) (early : Bool) :
    Structure p ((position early).file p (index early)) (wire p early) :=
  Split.structured (plain early) (values early).1 (picked early) p

end RCompress.Container.Transport.Alias

namespace RCompress.Container.Transport.Alias
open Placement

def base (early : Bool) : Nat := if early then 30 else 5

def save (b : Collection) (pos : Nat) (xs : Bytes) :=
  let c := Content.mk pos sourceHeader xs
  b.complete c (c.whole hidden)

def left (early : Bool) := save {} (base early) first
def right (early : Bool) := save (left early) (base early+25) second

def result (early : Bool) := if early then first else second

theorem chosen (early : Bool) : result early = first ∨ result early = second :=
  by cases early <;> simp [result]

theorem size (early : Bool) : (result early).length = 2 := by cases early <;> rfl

theorem lookup (early : Bool) :
    (right early).bank.resources.find? (fun r => r.start == 30) =
      some ⟨30,30,true,result early⟩ := by
  cases early <;> decide +kernel

theorem supply (p : Policy) (early : Bool) :
    Assembly.Supplies p (right early).bank useHeader.kind (base early+31) [pointer]
      (dict (result early)) := by
  have ref : Reference p (right early).bank useHeader.kind (base early+31)
      pointer (result early) :=
    .resource (r := ⟨30,30,true,result early⟩) rfl (at_iff.mp (lookup early))
      (Nat.le_refl _) (by change 30 < _;omega)
  refine ⟨[.raw (result early)],.cons (.raw ref) .nil,
    ⟨by change 1 ≤ 15;decide,by change 0 ≤ 1;decide⟩,?_,rfl⟩
  rw [Assembly.ordered]
  cases p.reversePrefixes <;> simp [dict,Assembly.streams,Ingredient.chunk]

theorem readHidden (p : Policy) (s : Brotli.Standard) (i k : Nat) (b : Collection)
    (idle : b.active = none) (xs : Bytes) (len : xs.length = 2) :
    Transition p s ⟨b,none⟩ (k+2) i (Piece.item sourceHeader xs) ⟨save b i xs,none⟩ k := by
  have h := Transition.item (p := p) (s := s) (m := ⟨b,none⟩) (k := k+2)
    (pos := i) (h := sourceHeader) (raw := sourceHeader.put) (xs := xs)
    (out := xs) (next := none) (collected := save b i xs)
    (.raw trivial (by omega)) (.whole (flags := hidden) rfl idle trivial)
  rw [len,Nat.add_sub_cancel] at h
  exact h

end RCompress.Container.Transport.Alias

namespace RCompress.Container.Transport.Alias
open Placement Builder

def complete (e : Bool) :=
  let i := base e+31
  let c := Content.mk i useHeader (result e)
  (right e).complete c (c.whole publicFlags)

def bodyRows (early : Bool) := locate (base early) (core pieces)

theorem run (p : Policy) (s : Brotli.Standard) (e : Bool) :
    ∃ t, Run p s {} 6 (bodyRows e) t 0 ∧ t.Final ∧ t.exported.visible = [result e] := by
  obtain ⟨t,cut,done⟩ := Channel.single (stream s (chosen e))
    (Nat.le_of_eq (size e))
  rw [size e] at cut
  let active := some (Active.mk t false)
  let dest := Machine.mk (complete e) active
  let start := Machine.mk (right e) none
  let here := base e+31
  have decoded : Decode p s start.collected.bank here useHeader.kind none 2
      body useHeader.codec active (result e) := by
    apply Decode.compressed (ch := Channel.init s.context ((dict (result e)).compile s) true)
      (n := 2) (dest := t)
    · exact .shared trivial (supply p e)
    · exact cut
  have step : Transition p s start 2 here (Piece.item useHeader body) dest 0 := by
    have h := Transition.item (raw := useHeader.put) (m := start) (h := useHeader)
      (collected := complete e) decoded (.whole (flags := publicFlags) rfl rfl trivial)
    rw [size e] at h
    exact h
  refine ⟨dest,?_,⟨done,rfl,Or.inl rfl⟩,?_⟩
  · have a : (Chunk.make (Piece.item sourceHeader first)).size = 6 := by decide +kernel
    have b : (Chunk.make (Piece.padding 18)).size = 19 := by decide +kernel
    have c : (Chunk.make (Piece.item sourceHeader second)).size = 6 := by decide +kernel
    simp only [bodyRows,core,pieces,List.map_cons,List.map_nil,locate,a,b,c]
    exact .cons (readHidden p s (base e) 4 {} rfl first rfl)
      (.cons .pad (.cons (readHidden p s (base e+25) 2 (left e) rfl second rfl)
        (.cons step .nil)))
  · rfl

end RCompress.Container.Transport.Alias

namespace RCompress.Container.Transport.Alias
open Placement Builder RCompress.Container.Stream

theorem price (early : Bool) : (Chunk.put (.directory (index early))).length = 25 :=
  (span_eq _).trans (values early).2.2.2.1

theorem bodyAt (e : Bool) :
    (position e).left ++ (position e).moved (index e) = bodyRows e ∧
      barrier ((position e).moved (index e)) = false := by
  rw [Split.moved,price,invariant]
  cases e with
  | false =>
    change rows pieces ++ [] = locate 5 (core pieces) ∧ barrier [] = false
    rw [List.append_nil,rows,offsets_eq];exact ⟨rfl,rfl⟩
  | true =>
    change [] ++ ((locate 5 (core pieces)).map (slide 25)) = locate 30 (core pieces) ∧ _
    rw [List.nil_append,← translated]
    exact ⟨rfl,rfl⟩

theorem decoded (p : Policy) (s : Brotli.Standard) (e : Bool) :
    ∃ a, Represents p s 6 (wire p.profile e) a ∧ a.visible = [result e] := by
  let u := position e
  let d := index e
  have ⟨pre,stop⟩ := bodyAt e
  have eq : finish p s 6 (u.file p.profile d).entries = finish p s 6 (bodyRows e) := by
    rw [Split.entries,Split.placement,List.append_assoc,List.cons_append,
      cuts _ _ _ _ _ (d := d) (f := u.footer) rfl rfl,stop,pre]
    rfl
  obtain ⟨t,exec,done,visible⟩ := run p s e
  have ok : finish p s 6 (u.file p.profile d).entries = some (t.exported,0) := by
    rw [eq]
    exact finish_iff.mpr ⟨t,exec,done,rfl⟩
  obtain ⟨z,go,endAt,reported⟩ := finish_iff.mp ok
  exact ⟨_,⟨_,z,0,file p.profile e,go,endAt,reported⟩,visible⟩

theorem changes (p : Policy) (s : Brotli.Standard) :
    unpack p s 6 (wire p.profile false) = some [[67,68]] ∧
    unpack p s 6 (wire p.profile true) = some [[65,66]] :=
  ⟨unpack_iff.mpr (decoded p s false),unpack_iff.mpr (decoded p s true)⟩

end RCompress.Container.Transport.Alias

namespace RCompress.Container.Transport.Alias
open RCompress.Container.Stream

theorem packets (p : Policy) (s : Brotli.Standard) (early guarded : Bool) {parts : List Bytes}
    (eq : parts.flatten = wire p.profile early) :
    (Packed.decode guarded p s 6 full parts).map (fun t => t.1.visible) = some [result early] := by
  have h := Packed.all guarded p s 6 parts
  have ok := unpack_iff.mpr (decoded p s early)
  rw [eq] at h
  rw [unpack,← h,Option.map_map] at ok
  exact ok

theorem target : threshold pieces = 31 ∧ front.pos = 5 ∧ back.pos = 53 := by
  refine ⟨by decide +kernel,(values true).2.2.2.2,(values false).2.2.2.2⟩

theorem fixed : Fixed back 25 ∧ ¬ Fixed front 25 := by
  rw [limit _ (by decide),limit _ (by decide)]
  change threshold pieces ≤ back.pos ∧ ¬threshold pieces ≤ front.pos
  rw [target.1,target.2.1,target.2.2]
  decide

end RCompress.Container.Transport.Alias
