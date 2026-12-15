import RCompress.Formats.Container.DirectoryMinimum

namespace RCompress.Container.Gaps
namespace Pack

open Builder

def recover (k base : Nat) : List Entry → Option (List (Fin k))
  | [] => some []
  | e::es => do
    if ok : base ≤ e.ptr ∧ e.ptr-base < k ∧ e.head = [3,2,0,0] then
      let tail ← recover k (base+(k+3)) es
      return ⟨e.ptr-base,ok.2.1⟩::tail
    else none

variable {k base : Nat} {xs : List (Fin k)} {es : List Entry}

theorem backward (base : Nat) (xs : List (Fin k)) :
    recover k base (headers base xs) = some xs := by
  induction xs generalizing base with
  | nil => rfl
  | cons a as ih =>
    rw [headers,recover]
    split
    next ok =>
      rw [ih,Option.bind_eq_bind,Option.bind_some]
      simp
    next bad => simp at bad

theorem inverse : recover k base es = some xs ↔ headers base xs = es := by
  constructor
  · induction es generalizing xs base with
    | nil => intro h;cases h;rfl
    | cons e es ih =>
      rw [recover]
      split
      next good =>
        intro h
        obtain ⟨rest,more,last⟩ := Option.bind_eq_some_iff.mp h
        cases last
        rw [headers,ih more]
        obtain ⟨pos,lt,head⟩ := good
        rw [Nat.add_sub_of_le pos,← head]
      next => intro h;contradiction
  · intro h;rw [← h,backward]

theorem read (c : Convention) (xs : List (Fin k)) :
    Frame.parse (data c xs) = some ⟨c.encode true,core (pieces xs)⟩ :=
  Frame.roundtrip (c.inverse true).2 write_piece

theorem captured (c : Convention) (xs : List (Fin k)) :
    let f := Frame.mk (c.encode true) (core (pieces xs))
    recover k 5 (f.entries.filterMap Located.entry) = some xs := by
  change recover k 5 ((rows (pieces xs)).filterMap Located.entry) = _
  rw [rows_eq,entries,backward]

end Pack
end RCompress.Container.Gaps

namespace RCompress.Container.Gaps.Pack

def save (c : Convention) (k n : Nat) (pos : 0 < k) (word : Bytes) : Option Nat := do
  let f ← Frame.parse word
  let xs ← recover k 5 (f.entries.filterMap Located.entry)
  if size : xs.length = n then
    if data c xs = word then some ((Choices.numbering k pos n).rank ⟨xs,size⟩) else none
  else none

def restore (c : Convention) (k n : Nat) (pos : 0 < k) (i : Nat) : Option Bytes :=
  let code := Choices.numbering k pos n
  if i < code.count then some (data c (code.unrank i).val) else none

variable {k n i : Nat} {pos : 0 < k} {c : Convention} {word : Bytes}

theorem record (c : Convention) (pos : 0 < k) (x : Choices k n) :
    save c k n pos (data c x.val) = some ((Choices.numbering k pos n).rank x) := by
  rw [save,read]
  have h := captured c x.val
  dsimp only at h
  simp only [Option.bind_eq_bind,Option.bind_some,h,x.property,↓reduceDIte,↓reduceIte]

theorem decode (c : Convention) (pos : 0 < k) (x : Choices k n) :
    restore c k n pos ((Choices.numbering k pos n).rank x) = some (data c x.val) := by
  simp [restore,Numbering.bound,Numbering.decode]

theorem save_iff : save c k n pos word = some i ↔
    ∃ x : Choices k n, data c x.val = word ∧ (Choices.numbering k pos n).rank x = i := by
  constructor
  · intro hit
    obtain ⟨f,_,next⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨ys,_,eq⟩ := Option.bind_eq_some_iff.mp next
    split at eq
    next good =>
      split at eq
      next yes => exact ⟨⟨ys,good⟩,yes,Option.some.inj eq⟩
      next => contradiction
    next => contradiction
  · rintro ⟨x,rfl,rfl⟩;exact record c pos x

theorem restore_iff : restore c k n pos i = some word ↔ save c k n pos word = some i := by
  constructor
  · dsimp only [restore]
    split
    next good =>
      intro hit
      apply save_iff.mpr
      exact ⟨_,Option.some.inj hit,Numbering.encode _ _ good⟩
    next => intro h;contradiction
  · intro h
    obtain ⟨x,rfl,rfl⟩ := save_iff.mp h
    exact decode c pos x

end RCompress.Container.Gaps.Pack

namespace RCompress.Container.Gaps.Pack

def resume (p : Policy) (s : Brotli.Standard) (k n : Nat) (pos : 0 < k)
    (i : Nat) (tail : Bytes) : Bool :=
  (restore p.profile.convention k n pos i).any (fun word => Accept p s word tail)

def Faithful (p : Policy) (s : Brotli.Standard) (k n capacity : Nat) :=
  ∃ (encode : Bytes → Nat) (run : Nat → Bytes → Bool),
    (∀ x : Choices k n, encode (data p.profile.convention x.val) < capacity) ∧
    ∀ (x : Choices k n) tail,
      run (encode (data p.profile.convention x.val)) tail =
        Accept p s (data p.profile.convention x.val) tail

theorem sharp (p : Policy) (s : Brotli.Standard) {k n cap : Nat}
    (pos : 0 < k) (room : Room k n) :
    Faithful p s k n cap ↔ k^n ≤ cap := by
  constructor
  · rintro ⟨enc,act,bound,law⟩
    exact (minimum p s pos room).mp
      ⟨fun x => enc (data p.profile.convention x.val),act,bound,law⟩
  · intro h
    refine ⟨fun b => (save p.profile.convention k n pos b).getD 0,resume p s k n pos,?_,?_⟩
    · intro x
      simp only [record,Option.getD_some]
      rw [← Choices.count pos n] at h
      exact Nat.lt_of_lt_of_le (Numbering.bound _ _) h
    · intro x tail
      simp only [record,Option.getD_some,resume,decode,Option.any_some]

end RCompress.Container.Gaps.Pack
