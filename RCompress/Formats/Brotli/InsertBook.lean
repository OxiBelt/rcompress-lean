import RCompress.Formats.Brotli.Fill

namespace RCompress.Brotli.Write
open Wire Uniform

/-- A transmitted prefix header and an encoder for its active symbols.
    Validity is relative to the symbols a client will emit. -/
structure Book where
  bits : Bits
  word : Nat → Bits

def Book.Agrees (b : Book) (c : Code) (s : Nat) := c.Active s ∧ b.word s = c.word s

def Book.Sends (b : Book) (n : Nat) (events : List Nat) :=
  ∃ c, (prefixCode n).accepts c b.bits ∧ ∀ s ∈ events, b.Agrees c s

def Book.singleton (n s : Nat) : Book := ⟨leaf n s,fun _ => []⟩

def symbols (xs : Bytes) := xs.map UInt8.toNat
def emit (b : Book) (xs : Bytes) := xs.flatMap (fun x => b.word x.toNat)

def layout (p : Distances) (lit cmd dist : Code) : Coding :=
  ⟨p,#[0],Array.replicate 64 0,Array.replicate 4 0,#[lit],#[cmd],#[dist]⟩

def codingTable (lit cmd dist : Code) := three false lit cmd dist

def describe (lit cmd dist : Book) := controls false ++
  (lit.bits ++ (cmd.bits ++ dist.bits))

variable {b l q d : Book} {xs : Bytes} {c lit cmd dist : Code} {s n : Nat}

theorem singleBook (fit : s < n) {events : List Nat} (only : ∀ i ∈ events, i = s) :
    (Book.singleton n s).Sends n events := by
  have read := leaf_read fit []
  rw [List.append_nil] at read
  refine ⟨.single s,accept_of_run read,fun i h => ?_⟩
  rw [only i h];exact ⟨rfl,rfl⟩

theorem read_codes (a : (prefixCode 256).accepts lit l.bits)
    (u : (prefixCode 704).accepts cmd q.bits) (v : (prefixCode 64).accepts dist d.bits) :
    (coding false).accepts ({},codingTable lit cmd dist) (describe l q d) := by
  have endCode := (prefixCode 64).run_append v []
  rw [List.append_nil] at endCode
  apply accept_of_run
  rw [describe,first13,Grammar.run_append _ a]
  simp only [Option.bind_eq_bind,Option.bind_some,Grammar.run_append _ u]
  rw [show distanceSize false = 64 by rfl,endCode];rfl

theorem agreement (ok : ∀ i ∈ symbols xs, b.Agrees c i) (x : UInt8) (m : x ∈ xs) :
    b.Agrees c x.toNat := ok _ (List.mem_map.mpr ⟨x,m,rfl⟩)

theorem literal_lookup {p : Distances} (t : ContextTables) (x y : UInt8) :
    (layout p lit cmd dist).literal 0 (contextID t 0 x y) = some lit := by
  have lt := context_bound t 0 x y
  simp [layout,Coding.literal,lt]

theorem read_as (p : Distances) (valid : ∀ i ∈ symbols xs, b.Agrees lit i) (cmd dist : Code)
    (t : ContextTables) (x y : UInt8) (rev : Bytes) (rest : Bits) :
    ∃ a z, (literals t (layout p lit cmd dist) {} x y rev xs.length).run (emit b xs ++ rest) =
      some (⟨{},a,z,rev.reverse ++ xs⟩,rest) := by
  induction xs generalizing rev x y with
  | nil => exact ⟨x,y,by simp [literals,emit]⟩
  | cons h xs ih =>
    obtain ⟨on,word⟩ := agreement valid h (List.mem_cons_self ..)
    have later : ∀ i ∈ symbols xs, b.Agrees lit i :=
      fun i m => valid _ (List.mem_cons_of_mem _ m)
    obtain ⟨a,z,seen⟩ := ih later h x (h::rev)
    refine ⟨a,z,?_⟩
    have bytes : emit b (h::xs) = b.word h.toNat ++ emit b xs := rfl
    rw [List.length_cons,bytes,word,List.append_assoc]
    change ((do
      let code ← Grammar.requireSome ((layout p lit cmd dist).literal 0 (contextID t 0 x y))
      let s ← code.symbol
      if s < 256 then
        literals t (layout p lit cmd dist) {} (UInt8.ofNat s) x (UInt8.ofNat s :: rev) xs.length
      else Grammar.reject) : Grammar Inserted).run _ = _
    simp only [literal_lookup,Grammar.requireSome,Grammar.run_bind,Grammar.run_pure,Option.bind_some,
      Code.consume on,h.toNat_lt,↓reduceIte,UInt8.ofNat_toNat,seen]
    simp [List.reverse_cons]

theorem read_bytes (valid : ∀ i ∈ symbols xs, b.Agrees lit i) (cmd dist : Code)
    (t : ContextTables) (x y : UInt8) (rev : Bytes) (rest : Bits) :
    ∃ a z, (literals t (codingTable lit cmd dist) {} x y rev xs.length).run (emit b xs ++ rest) =
      some (⟨{},a,z,rev.reverse ++ xs⟩,rest) :=
  read_as (Uniform.params false) valid cmd dist t x y rev rest

end RCompress.Brotli.Write
