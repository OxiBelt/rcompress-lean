import RCompress.Formats.Zstd.Reverse.DeferredBank

namespace RCompress.Zstd.Backward.Deferred.Pattern
open LZ

def lit : Pattern → Pattern
  | .nil => .nil
  | .one a _ t => .one a true t
  | .two a b _ y t => .two a b true y t
  | .three a b c _ y z t f => .three a b c true y z t f

def copy (d : Nat) : Pattern → Pattern
  | .nil => .one d false true
  | .one a x t =>
    if d = a then .one d false false else .two d a false x t
  | .two a b x y t =>
    if d = a then .two d b false y t
    else if d = b then .two d a false x false
    else .three d a b false x y t false
  | .three a b c x y z t f =>
    if d = a then .three d b c false y z t f
    else if d = b then .three d a c false x z t (!f)
    else .three d a b false x y false false

def update : Token → Pattern → Pattern
  | .lit _ => lit
  | .copy d _ => copy d

theorem valid {s : Pattern} (h : s.Valid) (t : Token) : (update t s).Valid := by
  cases t <;> cases s <;> simp [update,lit,copy,Valid,targets] at *
  all_goals grind [targets]

theorem literals (s : Pattern) : s.lit.book = literal s.book := by
  cases s
  case' three _ _ _ _ _ _ _ f => cases f
  all_goals simp [book,lit,literal,Entry.literal]

theorem copies {s : Pattern} (ok : s.Valid) (d : Nat) :
    (copy d s).book = (attach d s.book.isEmpty s.book).1 := by
  cases s with
  | nil => rfl
  | one a x t =>
    by_cases first : d = a <;>
      simp [copy,book,attach,collect,Entry.update,Entry.start,Prior.has,first]
  | two a b x y t =>
    have ne : a ≠ b := by simpa [Valid,targets] using ok
    by_cases first : d = a
    · subst d
      simp [copy,book,attach,collect,Entry.update,Entry.start,Prior.has]
    by_cases second : d = b <;>
      simp [copy,book,attach,collect,Entry.update,Entry.start,Prior.has,first,second,Ne.symm ne]
  | three a b c x y z t f =>
    have ne : a ≠ b := by simp [Valid,targets] at ok;grind
    by_cases first : d = a
    · subst d
      cases f <;> simp [copy,book,attach,collect,Entry.update,Entry.start,Prior.has]
    by_cases second : d = b
    · subst d
      cases f <;> simp [copy,book,attach,collect,Entry.update,Entry.start,Prior.has,Ne.symm ne]
    cases f <;> simp [copy,book,attach,collect,Entry.update,Entry.start,Prior.has,first,second]

theorem commutes {s : Pattern} (ok : s.Valid) (t : Token) :
    (update t s).book = (Deferred.next t s.book).1 := by
  cases t with
  | lit => exact literals s
  | copy => exact copies ok _

theorem preserve_last :
    (copy 5 (.one 4 false true)).book ≠ (two 5 4 false false false).book := by decide +kernel

end RCompress.Zstd.Backward.Deferred.Pattern
