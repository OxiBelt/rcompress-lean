import RCompress.Formats.Zstd.Catalogue.PublicProfiles

namespace RCompress.Zstd.Catalogue

structure Entry where
  slot : Nat
  src : Source
  deriving Repr,BEq,DecidableEq

inductive SetupError where
  | malformed (slot : Nat)
  | mismatch (slot label : Nat)
  | refused (label : Nat)
  | duplicate (slot : Nat)
  deriving Repr,BEq,DecidableEq

def Binds (c : Contract) (e : Entry) (d : Dictionary) :=
  Describes c.rule e.src d ∧ (e.slot = 0 ∨ e.slot = d.id) ∧ Authorizes c d.id e.src

def openEntry (c : Contract) (e : Entry) : Except SetupError Dictionary :=
  match Source.image c.rule e.src with
  | none => .error (.malformed e.slot)
  | some d =>
    if e.slot = 0 ∨ e.slot = d.id then
      if approval c d.id e.src then .ok d else .error (.refused d.id)
    else .error (.mismatch e.slot d.id)

variable {e : Entry} {c : Contract} {d a : Dictionary}

theorem openIff : openEntry c e = .ok d ↔ Binds c e d := by
  rw [openEntry,Binds,← imageIff]
  cases hit : Source.image c.rule e.src with
  | none => simp
  | some a =>
    dsimp only
    split
    · split <;> simp_all [approvalEq] <;> grind
    · simp_all;grind

theorem Binds.unique (p : Binds c e d) (q : Binds c e a) : d = a := p.1.unique q.1

theorem Binds.range (valid : Binds c e d) : e.slot < 2^32 ∧ d.id < 2^32 := by
  have := valid.1.bound
  rcases valid.2.1 with zero|alias <;> omega

theorem assignedSource (valid : Binds c e d) (scope : c.scope = .assigned)
    (reserved : Reserved d.id) : c.assignment d.id = some e.src := by
  have ok := valid.2.2
  simpa [Authorizes,scope,reserved] using ok

end RCompress.Zstd.Catalogue
