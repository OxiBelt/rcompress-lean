import RCompress.Formats.Container.Archive
import RCompress.Experiments.Container
import RCompress.Formats.Container.Store

namespace RCompress.Container.Transport

/-- A relabeling preserves the strict address order. Retaining all
    relative orders suffices, including a resource that straddles a gap. -/
def Ordered (f : Nat → Nat) := ∀ ⦃a b⦄, a < b → f a < f b

def shift (cut width i : Nat) := if i < cut then i else i+width

theorem increasing (cut width : Nat) : Ordered (shift cut width) := by
  intro a b lt
  rw [shift,shift];split <;> split <;> omega

theorem Ordered.equal {f : Nat → Nat} (h : Ordered f) {x y : Nat} : f x = f y ↔ x = y := by
  constructor
  · intro eq
    rcases Nat.lt_trichotomy x y with a|e|b
    · have := h a;omega
    · exact e
    · have := h b;omega
  · rintro rfl;rfl

theorem Ordered.less {f : Nat → Nat} (h : Ordered f) {x y : Nat} : f x < f y ↔ x < y := by
  constructor
  · intro lt
    rcases Nat.lt_trichotomy x y with a|e|b
    · exact a
    · rw [e] at lt;omega
    · have := h b;omega
  · exact fun lt => h lt

theorem Ordered.le {f : Nat → Nat} (h : Ordered f) {x y : Nat} : f x ≤ f y ↔ x ≤ y := by
  rw [← Nat.not_lt,← Nat.not_lt,h.less]

def source (f : Nat → Nat) : Source → Source
  | .chunk i => .chunk (f i)
  | .resource i => .resource (f i)
  | .hash name => .hash name

def ref (f : Nat → Nat) (x : Ref) : Ref := {x with source := source f x.source}

def codec (f : Nat → Nat) : Codec → Codec
  | .shared n rs => .shared n (rs.map (ref f))
  | x => x

def header (f : Nat → Nat) (h : Header) := {h with codec := codec f h.codec}

def content (f : Nat → Nat) (x : Content) :=
  {x with offset := f x.offset,header := header f x.header}

def resource (f : Nat → Nat) (x : Resource) := {x with start := f x.start,stop := f x.stop}

def bank (f : Nat → Nat) (x : Bank) : Bank :=
  ⟨x.chunks.map (content f),x.resources.map (resource f)⟩

end RCompress.Container.Transport

namespace RCompress.Container.Transport

variable {f : Nat → Nat} (h : Ordered f)
include h

theorem find {α : Type} (rename : α → α) (key : α → Nat)
    (ok : ∀ a, key (rename a) = f (key a)) (i : Nat) (xs : List α) :
    (xs.map rename).find? (fun a => key a == f i) =
      (xs.find? (fun a => key a == i)).map rename := by
  have predicates : (fun a => key a == f i) ∘ rename = (fun a => key a == i) := by
    funext a
    rw [Function.comp_apply,ok,Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,h.equal]
  rw [List.find?_map,predicates]

theorem read (p : Policy) (b : Bank) (k : Kind) (i : Nat) (r : Ref) :
    readRef p (bank f b) k (f i) (ref f r) = readRef p b k i r := by
  obtain ⟨s,v⟩ := r
  cases v with
  | hash => rfl
  | chunk ptr =>
    simp only [readRef,bank,ref,source,
      find h (content f) Content.offset (fun _ => rfl)]
    cases b.chunks.find? (fun c => c.offset == ptr) with
    | none => rfl
    | some x =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,content,header,h.less]
  | resource ptr =>
    simp only [readRef,bank,ref,source,
      find h (resource f) Resource.start (fun _ => rfl)]
    cases b.resources.find? (fun r => r.start == ptr) with
    | none => rfl
    | some x =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,resource,h.less,h.le]

theorem resolve (p : Policy) (b : Bank) (k : Kind) (i : Nat) (r : Ref) :
    Ingredient.resolve p (bank f b) k (f i) (ref f r) = Ingredient.resolve p b k i r := by
  rw [Ingredient.resolve,read h];rfl

theorem assemble (p : Policy) (b : Bank) (k : Kind) (i : Nat) (rs : List Ref) :
    Assembly.get p (bank f b) k (f i) (rs.map (ref f)) = Assembly.get p b k i rs := by
  have eq : Ingredient.resolve p (bank f b) k (f i) ∘ ref f =
      Ingredient.resolve p b k i := funext (resolve h p b k i)
  rw [Assembly.get,List.mapM_map,eq];rfl

theorem connect_eq (p : Policy) (s : Brotli.Standard) (b : Bank)
    (k : Kind) (i : Nat) (old : Live) (c : Codec) :
    connect p s (bank f b) (f i) k old (codec f c) = connect p s b i k old c := by
  cases c with
  | shared n rs => rw [codec,connect,assemble h];rfl
  | _ => rfl

theorem decode (p : Policy) (s : Brotli.Standard) (b : Bank) (k : Kind)
    (i limit : Nat) (old : Live) (raw : Bytes) (c : Codec) :
    decodeItem p s (bank f b) (f i) k old limit raw (codec f c) =
      decodeItem p s b i k old limit raw c := by
  have eq : codec f c = .raw ↔ c = .raw := by cases c <;> simp [codec]
  simp only [decodeItem,eq,connect_eq h]

end RCompress.Container.Transport
