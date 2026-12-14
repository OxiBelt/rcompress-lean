import RCompress.Experiments.TradeTables
import RCompress.Formats.Shared.Direct

namespace RCompress.Shared.Sharp
open Wire Brotli Uniform

def cmd := One.q 4

def coder (b : Bool) (d : Nat) : Coding :=
  {One.code d 4 with params := params b}

def declaration (b : Bool) (d : Nat) :=
  controls false ++ (leaf 256 0 ++ (leaf 704 (tagOf cmd) ++
    leaf (params b).alphabet (One.tag d)))

def body (d : Nat) := tailOf cmd ++ One.payload d

variable {b : Bool} {d : Nat}

theorem tagOK (permitted : (params b).allowed (One.tag d)) :
    distanceBookOK (params b) (.single (One.tag d)) := by
  have shape : (params b).Physical := ⟨Nat.zero_le _,Nat.zero_le _⟩
  have all : (Code.single (One.tag d)).Limited (params b).alphabet := by
    intro i eq
    change One.tag d = i at eq
    exact eq ▸ permitted.1
  apply (Bounded.accepted shape (by decide : 13 ≤ 63) all).mpr
  intro i eq
  change One.tag d = i at eq
  exact eq ▸ (Distances.allowed_cut shape).mp permitted

theorem declared (permitted : (params b).allowed (One.tag d)) :
    (coding b).accepts ({},coder b d) (declaration b d) := by
  let booksOnly : Grammar (Categories × Coding) := do
    let lit ← Grammar.many (prefixCode 256) 1
    let commands ← Grammar.many (prefixCode 704) 1
    let dist ← Grammar.many (prefixCode (params b).alphabet) 1
    if dist.all (distanceBookOK (params b)) then
      return ({},⟨params b,#[0],Array.replicate 64 0,Array.replicate 4 0,
        lit.toArray,commands.toArray,dist.toArray⟩)
    else Grammar.reject
  have first (xs : Bits) :
      (coding b).run (controls false ++ xs) = booksOnly.run xs := rfl
  have endTag := leaf_read permitted.1 []
  rw [List.append_nil] at endTag
  apply accept_of_run
  rw [declaration,first]
  simp only [booksOnly,Grammar.many,Grammar.run_bind,leaf_read (by decide : 0 < 256),
    leaf_read (by decide +kernel : tagOf cmd < 704),endTag,Option.bind_some,Grammar.run_pure,
    List.all_cons,tagOK permitted,List.all_nil,Bool.and_self,↓reduceIte]
  rfl

theorem reference_bits (pos : 0 < d) (permitted : (params b).allowed (One.tag d)) (e : Environment) (h : History) :
    (reference e.context (coder b d) {} h.recent cmd ⟨{},h.prior 1,h.prior 2,[]⟩).run
      (One.payload d) = some ((Split.link e h d 4,{}),[]) := by
  have number := (params b).inverse_read h.recent pos permitted []
  simp only [List.append_nil] at number
  change ((coder b d).params.distance h.recent (One.tag d)).run
    (One.payload d) = _ at number
  have tree : (coder b d).distance 0 4 = some (.single (One.tag d)) :=
    One.distance_book _ _
  have step : ({} : Category).request.run (One.payload d) =
      some ({},One.payload d) := rfl
  have mode : (coder b d).modes[0]? = some 0 := rfl
  simp only [reference,show cmd.implicitDistance = false by rfl,Bool.false_eq_true,↓reduceIte,
    Grammar.run_bind,step,Option.bind_some,show cmd.copy = 4 by rfl,tree,Grammar.requireSome,
    Code.symbol,Grammar.run_pure,number,mode]
  rfl

end RCompress.Shared.Sharp
