import RCompress.Formats.Brotli.PhraseBody
import RCompress.Algorithms.HashGreedy

namespace RCompress.Brotli.Encode
open Wire LZ

def normal (w : Nat) := Window.mk w false
def legal (w : Nat) := 10 ≤ w ∧ w ≤ 24

def limits (w minCopy : Nat) : Limits := ⟨(normal w).size,max 2 minCopy,16777216⟩

structure Source (w : Nat) where
  minCopy : Nat
  tokens : Bytes → List Token
  valid : ∀ xs, Expands (limits w minCopy) [] (tokens xs) xs

def greedy (w minCopy slots depth : Nat) : Source w :=
  let p := limits w minCopy
  ⟨minCopy,Graph.encode p slots depth [],Graph.encode_spec p slots depth []⟩

def block (mode : Config) (n : Nat) (bs : Books) (packets : List Packet) :=
  Uniform.finalHeader n ++ (preludeBits mode bs ++ data mode.params bs packets)

def emit (w : Nat) (mode : Config) (n : Nat) (bs : Books) (packets : List Packet) :=
  pack ((normal w).wire ++ block mode n bs packets)

variable {lim : Limits} {prior xs : Bytes} {ps : List Phrase} {packets : List Packet}
  {w n : Nat} {mode : Config} {bs : Books} {t : Recent} {e : Environment} {h : History}

theorem last (room : lim.window ≤ e.window) (window : e.large = false) (pos : Nat)
    (path : Meaning lim prior ps xs) (past : h.bytes.toList = prior) (size : Write.fits xs)
    (sched : Schedule mode.params h.recent ps packets t) (books : Sends mode.params bs packets) :
    ∃ out, MetaBlock e pos h true out (block mode xs.length bs packets) ∧
      out.bytes.toList = prior ++ xs ∧ out.recent = t := by
  obtain ⟨trees,described,compatible⟩ := books.wire
  obtain ⟨out,body,eq,done⟩ := meaning_body room path past sched compatible
  have read := preamble described
  rw [← window] at read
  exact ⟨out,.block (Uniform.final_ok size.1 size.2)
    (.commands ⟨_,_,_,_,read,body,rfl⟩),eq,done⟩

theorem stream (width : legal w) (path : Meaning (limits w n) [] ps xs) (size : Write.fits xs)
    (sched : Schedule mode.params {} ps packets t) (books : Sends mode.params bs packets)
    (ctx : ContextTables) (src : Sources) :
    Stream ctx src false (emit w mode xs.length bs packets) xs := by
  have opening : (window false).accepts (normal w) (normal w).wire := by
    have read := window_read (shared := false) (w := normal w) ⟨width.1,width.2⟩ []
    rw [List.append_nil] at read
    exact accept_of_run read
  obtain ⟨out,metaBlock,data,_⟩ := last (e := environment ctx src (normal w)) (h := {})
    (Nat.le_refl _) rfl (normal w).wire.length path rfl size sched books
  exact ⟨_,_,_,_,opening,.last metaBlock,data.symm,unpack_pack _⟩

theorem size_bound (width : legal w) :
    (normal w).size ≤ 16777200 := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) width.2
  rw [normal,Window.size];simp only;omega

def Feasible (w : Nat) (p : Phrase) : Prop :=
  match p with
  | .tail xs => 0 < xs.length ∧ xs.length ≤ 16777216
  | .back xs d k => 0 < d ∧ d ≤ (normal w).size ∧ 2 ≤ k ∧ xs.length+k ≤ 16777216

theorem eligible (path : Meaning (limits w n) prior ps xs) (cap : xs.length ≤ 16777216) :
    ∀ p ∈ ps, Feasible w p := by
  induction path with
  | nil => simp
  | literals pos => exact List.forall_mem_cons.mpr ⟨⟨pos,cap⟩,by simp⟩
  | copy range len copy _ ih =>
    simp only [List.length_append] at cap
    have lower : max 2 n ≤ _ := range.2.2.1
    exact List.forall_mem_cons.mpr ⟨⟨copy.1,range.1,by omega,by omega⟩,ih (by omega)⟩

end RCompress.Brotli.Encode
