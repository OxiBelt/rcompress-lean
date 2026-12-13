import RCompress.Formats.Brotli.InsertBook

namespace RCompress.Brotli.Write
open Wire Uniform

def fits (xs : Bytes) := 0 < xs.length ∧ xs.length ≤ 16777216

instance (xs : Bytes) : Decidable (fits xs) := by unfold fits;infer_instance

def literalBooks (b : Book) (n : Nat) :=
  describe b (.singleton 704 (tagOf (fillCommand n))) (.singleton 64 0)

def block (b : Book) (xs : Bytes) :=
  finalHeader xs.length ++ (literalBooks b xs.length ++ (tailOf (fillCommand xs.length) ++ emit b xs))

def write (b : Book) (xs : Bytes) := pack (false::block b xs)

def tables (c : Code) (n : Nat) :=
  codingTable c (.single (tagOf (fillCommand n))) (.single 0)

variable {b : Book} {xs : Bytes} {c : Code} {n : Nat}

theorem fill_valid (hi : n ≤ 16777216) : (fillCommand n).Valid :=
  ⟨by simp [fillCommand];omega,by simp [fillCommand],by simp [fillCommand],by simp [fillCommand]⟩

theorem fill_read (hi : n ≤ 16777216) (lit : Code) (rest : Bits) :
    (command (tables lit n) {}).run (tailOf (fillCommand n) ++ rest) = some ((fillCommand n,{}),rest) :=
  Uniform.command_read false 0 0 (fill_valid hi) rest

theorem inserted (room : fits xs) (usable : ∀ i ∈ symbols xs, b.Agrees c i)
    (e : Environment) (h : History) :
    Body e (tables c xs.length) {} h xs.length (h.put xs)
      (tailOf (fillCommand xs.length) ++ emit b xs) := by
  let op : Instruction := ⟨xs,none,{}⟩
  let next := h.put xs
  have len : next.bytes.size = h.bytes.size + xs.length := by simp [next,History.put]
  have accepted : (plan e (tables c xs.length) {} h xs.length).accepts op
      (tailOf (fillCommand xs.length) ++ emit b xs) := by
    apply accept_of_run
    obtain ⟨x,y,got⟩ := read_bytes usable (.single (tagOf (fillCommand xs.length))) (.single 0)
      e.context (h.prior 1) (h.prior 2) [] []
    rw [List.append_nil] at got
    change (literals e.context (tables c xs.length) {} (h.prior 1) (h.prior 2) [] xs.length).run _ = _
      at got
    simp only [plan,instruction,Grammar.run_bind,fill_read room.2,Option.bind_some,
      show (fillCommand xs.length).insert = xs.length by rfl,gt_iff_lt,Nat.lt_irrefl,
      ↓reduceIte,got,Grammar.run_pure]
    rfl
  have done : Body e (tables c xs.length) op.categories next
      (xs.length-(next.bytes.size-h.bytes.size)) next [] := by
    rw [len,Nat.add_sub_cancel_left,Nat.sub_self]
    exact .endBlock rfl
  exact List.append_nil (tailOf (fillCommand xs.length) ++ emit b xs) ▸ Body.command room.1 accepted (show True from trivial) rfl
    (Nat.le_of_eq len) done

theorem final (room : fits xs) (book : b.Sends 256 (symbols xs)) (e : Environment)
    (ordinary : e.large = false) (pos : Nat) (h : History) :
    MetaBlock e pos h true (h.put xs) (block b xs) := by
  obtain ⟨c,read,available⟩ := book
  have cmd := leaf_read (command_roundtrip (fill_valid room.2) []).1 []
  have dist := leaf_read (by decide : 0 < 64) []
  rw [List.append_nil] at cmd dist
  have codes := read_codes (l := b)
    (q := .singleton 704 (tagOf (fillCommand xs.length))) (d := .singleton 64 0)
    read (accept_of_run cmd) (accept_of_run dist)
  rw [← ordinary] at codes
  exact .block (final_ok room.1 room.2) (.commands
    ⟨_,_,_,_,codes,inserted room available e h,rfl⟩)

theorem stream (room : fits xs) (book : b.Sends 256 (symbols xs)) (ctx : ContextTables)
    (src : Sources) : Stream ctx src false (write b xs) xs := by
  have w : (window false).accepts ⟨16,false⟩ [false] := accept_of_run rfl
  exact ⟨_,_,_,_,w,.last (final room book _ rfl _ {}),by simp [History.put],unpack_pack _⟩

theorem roundtrip (room : fits xs) (book : b.Sends 256 (symbols xs)) (s : Standard)
    (budget : xs.length ≤ n) : decompress s n (write b xs) = some xs :=
  decode_iff.mpr ⟨budget,stream room book _ _⟩

end RCompress.Brotli.Write
