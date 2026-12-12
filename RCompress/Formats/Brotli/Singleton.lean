import RCompress.Formats.Brotli.Aligned

namespace RCompress.Brotli.Uniform
open Wire

def leaf (limit x : Nat) := low 2 1 ++ simpleBits limit [x] false

theorem leaf_read {x limit : Nat} (ok : x < limit) (r : Bits) :
    (prefixCode limit).run (leaf limit x ++ r) = some (.single x,r) := by
  exact read_simple (by simp) (fun _ => rfl) (by simpa using ok)
    (by simp [simpleBook,ok]) _

theorem leaf_length (limit x : Nat) : (leaf limit x).length = 4 + alphabetBits limit := by
  simp [leaf,simpleBits,putFields]
  omega

variable (direct : Bool)

def controls := List.replicate 5 false ++ direct :: List.replicate 7 false
def distanceSize := if direct then 65 else 64
def params : Distances := ⟨0,if direct then 1 else 0,false⟩

def triple (b : UInt8) (q : Command) (d : Nat) :=
  controls direct ++ (leaf 256 b.toNat ++ (leaf 704 (tagOf q) ++ leaf (distanceSize direct) d))

def three (lit cmd dist : Code) : Coding :=
  ⟨(params direct),#[0],Array.replicate 64 0,Array.replicate 4 0,#[lit],#[cmd],#[dist]⟩

def books (b : UInt8) (q : Command) (d : Nat) :=
  three direct (.single b.toNat) (.single (tagOf q)) (.single d)

theorem first13 (xs : Bits) :
    (coding false).run (controls direct ++ xs) = (do
      let (lit,a) ← (prefixCode 256).run xs
      let (cmd,r) ← (prefixCode 704).run a
      let (dist,z) ← (prefixCode (distanceSize direct)).run r
      return (({},three direct lit cmd dist),z)) := by
  let finish : Grammar (Categories × Coding) := do
    let lit ← Grammar.many (prefixCode 256) 1
    let cmd ← Grammar.many (prefixCode 704) 1
    let dist ← Grammar.many (prefixCode (distanceSize direct)) 1
    if dist.all (distanceBookOK (params direct)) then
      return ({},⟨(params direct),#[0],Array.replicate 64 0,Array.replicate 4 0,
        lit.toArray,cmd.toArray,dist.toArray⟩)
    else Grammar.reject
  have e : (coding false).run (controls direct ++ xs) = finish.run xs := by
    cases direct <;> rfl
  rw [e]
  simp only [finish,Grammar.many,Grammar.run_bind,Grammar.run_pure,Option.bind_eq_bind,
    Option.bind_some]
  cases (prefixCode 256).run xs with
  | none => rfl
  | some p =>
    obtain ⟨a,r⟩ := p
    simp only [Option.bind_some]
    cases (prefixCode 704).run r with
    | none => rfl
    | some p =>
      obtain ⟨b,s⟩ := p
      simp only [Option.bind_some]
      cases (prefixCode (distanceSize direct)).run s <;> rfl

theorem triple_read {q : Command} {d : Nat} (b : UInt8) (valid : q.Valid) (dist : d < distanceSize direct) :
    (coding false).accepts ({},books direct b q d) (triple direct b q d) := by
  apply accept_of_run
  rw [triple,first13,leaf_read b.toNat_lt]
  simp only [Option.bind_eq_bind,Option.bind_some,leaf_read (command_roundtrip valid []).1]
  have read := leaf_read dist []
  rw [List.append_nil] at read
  rw [read]
  rfl

theorem triple_length (b : UInt8) (q : Command) (d : Nat) :
    (triple direct b q d).length = 49 + direct.toNat := by
  simp only [triple,List.length_append,leaf_length]
  cases direct <;> rfl

theorem literal_lookup (b : UInt8) (q : Command) (d : Nat)
    (t : ContextTables) (x y : UInt8) :
    (books direct b q d).literal 0 (contextID t 0 x y) = some (.single b.toNat) := by
  have lt := context_bound t 0 x y
  simp [books,three,Coding.literal,lt]

theorem command_read (b : UInt8) {q : Command} (d : Nat) (valid : q.Valid) (r : Bits) :
    (command (books direct b q d) {}).run (tailOf q ++ r) = some ((q,{}),r) := by
  obtain ⟨fit,read⟩ := command_roundtrip valid r
  change (if tagOf q < 704 then do
      let v ← commandLengths (tagOf q)
      pure (v,({} : Category))
    else Grammar.reject).run _ = _
  simp only [fit,↓reduceIte,Grammar.run_bind,read,Option.bind_some,Grammar.run_pure]

theorem literal_read (b : UInt8) (q : Command) (d : Nat) (t : ContextTables)
    (x y : UInt8) (rev : Bytes) (n : Nat) (r : Bits) :
    ∃ a z, (literals t (books direct b q d) {} x y rev n).run r =
      some (⟨{},a,z,rev.reverse ++ List.replicate n b⟩,r) := by
  induction n generalizing rev x y with
  | zero => exact ⟨x,y,by simp [literals]⟩
  | succ n ih =>
    obtain ⟨a,z,e⟩ := ih b x (b::rev)
    refine ⟨a,z,?_⟩
    have next : (literals t (books direct b q d) {} x y rev (n+1)).run r =
        (literals t (books direct b q d) {} b x (b::rev) n).run r := by
      change ((do
        let book ← Grammar.requireSome ((books direct b q d).literal 0 (contextID t 0 x y))
        let s ← book.symbol
        if s < 256 then literals t (books direct b q d) {} (UInt8.ofNat s) x (UInt8.ofNat s :: rev) n
        else Grammar.reject) : Grammar Inserted).run r = _
      simp [literal_lookup,Grammar.requireSome,Code.symbol,b.toNat_lt]
    rw [next,e,List.reverse_cons,List.append_assoc,List.singleton_append,List.replicate_succ]

end RCompress.Brotli.Uniform
