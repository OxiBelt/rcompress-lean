import RCompress.Formats.Brotli.Reference.SingleTree

namespace RCompress.Brotli.Singleton
open Wire Encode

open Shared

def readTrees (p : Distances) : Grammar (Categories × Coding) := do
  let lit ← Grammar.many (prefixCode 256) 1
  let cmd ← Grammar.many (prefixCode 704) 1
  let dis ← Grammar.many (prefixCode p.alphabet) 1
  if dis.all (distanceBookOK p) then
    return ({},⟨p,#[0],Array.replicate 64 0,Array.replicate 4 0,
      lit.toArray,cmd.toArray,dis.toArray⟩)
  else Grammar.reject

theorem readControls (c : Choice) (rest : Bits) :
    (coding c.window.large).run (c.controls++rest) = (readTrees c.machine).run rest := by
  have cat (tail : Bits) : category.run (false::tail) = some ({},tail) := rfl
  simp only [Choice.controls,List.cons_append,List.nil_append,List.append_assoc,
    coding,Grammar.run_bind,cat,Option.bind_some,Grammar.run_field,
    readLow_emit (show c.config.1.val < 2^2 from c.config.1.isLt),
    readLow_emit (show c.config.2.val < 2^4 from c.config.2.isLt)]
  rfl

theorem header {c : Choice} {d n : Nat} (good : c.Valid d) (cmd : (One.q n).Valid) :
    (coding c.window.large).accepts ({},c.tables n) (c.books n) := by
  have tag : c.index.code < c.machine.alphabet := good.2.1.1
  have final := Uniform.leaf_read tag []
  rw [List.append_nil] at final
  apply accept_of_run
  rw [Choice.books,readControls]
  simp only [readTrees,Grammar.many,Grammar.run_bind,Grammar.run_pure,Option.bind_some,
    Uniform.leaf_read (by decide : 0 < 256),Uniform.leaf_read (command_roundtrip cmd []).1,
    final,List.all_cons,List.all_nil,guard good,Bool.and_true,↓reduceIte]
  rfl

end RCompress.Brotli.Singleton
