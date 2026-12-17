import RCompress.Formats.Zstd.Catalogue.FailureSummary

namespace RCompress.Zstd.Catalogue

/-- An installed book is indexed by the contract used to validate it.
    The existence witness is a proposition, not a runtime copy of the manifest. -/
structure Store (c : Contract) where
  book : Book
  built : ∃ es, compile c es = .ok book

def provision (c : Contract) (es : List Entry) : Except SetupError (Store c) :=
  match hit : compile c es with
  | .error err => .error err
  | .ok t => .ok ⟨t,es,hit⟩

variable {c : Contract} {es : List Entry} {s : Store c}

def Store.select (s : Store c) (i : Nat) := request c s.book i
def Store.settings (s : Store c) := installedPolicy c s.book

theorem Store.selectEq (s : Store c) : s.select = Report.choose s.settings := by
  obtain ⟨_,ok⟩ := s.built
  exact funext (requestEq ok)

theorem provisionIff : provision c es = .ok s ↔ compile c es = .ok s.book := by
  rw [provision]
  cases s
  split
  next err hit => rw [hit];simp
  next t hit => simp [hit]

theorem provisionable (c : Contract) (es : List Entry) :
    (∃ s, provision c es = .ok s) ↔ Valid c es := by
  rw [← compiled]
  constructor
  · rintro ⟨s,found⟩
    exact ⟨_,provisionIff.mp found⟩
  · rintro ⟨t,ok⟩
    exact ⟨⟨t,es,ok⟩,provisionIff.mpr ok⟩

theorem selection (hit : provision c es = .ok s) (id : Nat) (d : Dictionary) :
    s.select id = .ok d ↔ Resolves c es id d := by
  rw [Store.selectEq]
  exact reportOk (provisionIff.mp hit)

end RCompress.Zstd.Catalogue
