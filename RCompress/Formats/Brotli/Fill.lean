import RCompress.Formats.Brotli.Singleton

namespace RCompress.Brotli.Uniform
open Wire

/-- Number of extra nibbles over the mandatory four. -/
def extra (n : Nat) := if n ≤ 65536 then 0 else if n ≤ 1048576 then 1 else 2

def finalHeader (n : Nat) := [true,false] ++ low 2 (extra n) ++ low (16+4*extra n) (n-1)

theorem final_ok {n : Nat} (lo : 0 < n) (hi : n ≤ 16777216) :
    header.accepts ⟨true,.coded n⟩ (finalHeader n) := by
  apply accept_of_run
  have size : extra n < 3 := by unfold extra; grind
  have fit : n-1 < 2^(16+4*extra n) := by
    unfold extra; split <;> try omega
    split <;> omega
  have valid : ¬(extra n ≠ 0 ∧ n-1 < 2^(12+4*extra n)) := by
    unfold extra; split <;> try omega
    split <;> omega
  have got : readLow (16+4*extra n) (low (16+4*extra n) (n-1)) = some (n-1,[]) := by
    simpa using readLow_emit fit []
  simp [header,details,finalHeader,readLow_emit (by omega : extra n < 2^2),
    Nat.ne_of_lt size,got,valid,Nat.sub_add_cancel lo]

variable (direct : Bool)

def write (b : UInt8) (n : Nat) (q : Command) (d : Nat) (data : Bits) :=
  pack (false :: (finalHeader n ++ (triple direct b q d ++ data)))

theorem write_size (b : UInt8) (n : Nat) (q : Command) (d : Nat) (data : Bits) :
    (write direct b n q d data).length = (77+direct.toNat+4*extra n+data.length)/8 := by
  rw [write,pack_length]
  simp only [finalHeader,List.length_cons,List.length_append,List.length_nil,low_length,triple_length]
  omega

theorem write_spec {b : UInt8} {n : Nat} {q : Command} {d : Nat} {data : Bits}
    {ctx : ContextTables} {src : Sources} {h : History} {out : Bytes}
    (lo : 0 < n) (hi : n ≤ 16777216) (valid : q.Valid) (dist : d < distanceSize direct)
    (body : Body (environment ctx src ⟨16,false⟩) (books direct b q d) {} {} n h data)
    (eq : out = h.bytes.toList) :
    Stream ctx src false (write direct b n q d data) out := by
  have w : (window false).accepts ⟨16,false⟩ [false] := accept_of_run rfl
  exact ⟨_,_,_,_,w,.last (.block (final_ok lo hi)
    (.commands ⟨_,_,_,_,triple_read direct b valid dist,body,rfl⟩)),eq,unpack_pack _⟩

theorem last_insert {q : Command} (b : UInt8) (d : Nat) {n : Nat} (eq : q.insert = n)
    (pos : 0 < n) (valid : q.Valid) (e : Environment) (h : History) :
    Body e (books direct b q d) {} h n (h.put (List.replicate n b)) (tailOf q) := by
  let op : Instruction := ⟨List.replicate n b,none,{}⟩
  let next := h.put op.literals
  have len : next.bytes.size = h.bytes.size + n := by simp [next,History.put,op]
  have planOk : (plan e (books direct b q d) {} h n).accepts op (tailOf q) := by
    apply accept_of_run
    have read := command_read direct b d valid []
    rw [List.append_nil] at read
    obtain ⟨x,y,got⟩ := literal_read direct b q d e.context (h.prior 1) (h.prior 2) [] n []
    simp only [plan,instruction,Grammar.run_bind,read,Option.bind_some,eq,gt_iff_lt,
      Nat.lt_irrefl,↓reduceIte,got,Grammar.run_pure]
    rfl
  have done : Body e (books direct b q d) op.categories next
      (n-(next.bytes.size-h.bytes.size)) next [] := by
    rw [len,Nat.add_sub_cancel_left,Nat.sub_self]
    exact .endBlock rfl
  exact List.append_nil (tailOf q) ▸ Body.command pos planOk (show True from trivial) rfl
    (Nat.le_of_eq len) done

def fillCommand (n : Nat) : Command := ⟨n,2,false⟩

def fill (b : UInt8) (n : Nat) := write false b n (fillCommand n) 0 (tailOf (fillCommand n))

theorem fill_spec (ctx : ContextTables) (src : Sources) (b : UInt8) {n : Nat}
    (lo : 0 < n) (hi : n ≤ 16777216) : Stream ctx src false (fill b n) (List.replicate n b) := by
  have valid : (fillCommand n).Valid := ⟨by simp [fillCommand];omega,by simp [fillCommand],
    by simp [fillCommand],by simp [fillCommand]⟩
  exact write_spec false lo hi valid (by decide : 0 < distanceSize false)
    (last_insert false (n := n) b 0 rfl lo valid _ {}) (by simp [History.put])

theorem fill_roundtrip (s : Standard) (b : UInt8) {n k : Nat}
    (lo : 0 < n) (hi : n ≤ 16777216) (budget : n ≤ k) :
    decompress s k (fill b n) = some (List.replicate n b) :=
  decode_iff.mpr ⟨by simpa using budget, fill_spec _ _ _ lo hi⟩

end RCompress.Brotli.Uniform
