import RCompress.Formats.Brotli.InstructionTransfer
import RCompress.Experiments.PeakCoding
import RCompress.Formats.Brotli.Singleton

namespace RCompress.Brotli.Bridge.Extreme
open Wire Limit.Peak Uniform

def preludeBits := [false,false] ++ (catBits ++ (List.replicate 9 false ++
  (putSmallCount 256 ++ (mapWire 1024 ++ (leaf 256 0 ++ leaf 704 136)))))

def staticPart : Control :=
  ⟨⟨{},{},largeCategory⟩,⟨0,0⟩,256,#[0],Array.replicate 64 0,(positions 1024).toArray,
    #[.single 0],#[.single 136]⟩

theorem prelude_read (tail : Bits) :
    control.run (preludeBits ++ tail) = some (staticPart,tail) := by
  have categoryOne (r : Bits) : category.run ([false] ++ r) = some ({},r) := rfl
  have first (r : Bits) : (Grammar.many (prefixCode 256) 1).run (leaf 256 0 ++ r) =
      some ([.single 0],r) := by
    simp only [Grammar.many,Grammar.run_bind,leaf_read (by decide : 0 < 256),
      Option.bind_some,Grammar.run_pure]
  have second (r : Bits) : (Grammar.many (prefixCode 704) 1).run (leaf 704 136 ++ r) =
      some ([.single 136],r) := by
    simp only [Grammar.many,Grammar.run_bind,leaf_read (by decide : 136 < 704),
      Option.bind_some,Grammar.run_pure]
  have part : preludeBits ++ tail = [false] ++ ([false] ++ (catBits ++
      (low 2 0 ++ (low 4 0 ++ (low 2 0 ++ ([false] ++ (putSmallCount 256 ++
        (mapWire 1024 ++ (leaf 256 0 ++ (leaf 704 136 ++ tail)))))))))) := by
    simp only [preludeBits,List.append_assoc];rfl
  rw [part,control]
  refine Limit.Peak.join categoryOne ?_
  refine Limit.Peak.join categoryOne ?_
  refine Limit.Peak.join catRead ?_
  refine Limit.Peak.join (g := Grammar.field 2) (x := 0) (fun _ => rfl) ?_
  refine Limit.Peak.join (g := Grammar.field 4) (x := 0) (fun _ => rfl) ?_
  refine Limit.Peak.join (g := Grammar.fields 2 1) (x := [0]) (fun _ => rfl) ?_
  refine Limit.Peak.join (g := small) (x := 1) (fun _ => rfl) ?_
  have zeros (r : Bits) : (contextMap 64 1).run r = some (Array.replicate 64 0,r) := rfl
  simp only [show 64*1 = 64 by decide]
  rw [Grammar.run_bind,zeros,Option.bind_some]
  dsimp only
  refine Limit.Peak.join (small_emit (by decide : 1 ≤ 256) (by decide)) ?_
  simp only [show largeCategory.size = 256 by rfl,show 4*256 = 1024 by decide]
  refine Limit.Peak.join (map_read (by decide : 256 ≤ 1024)) ?_
  refine Limit.Peak.join first ?_
  refine Limit.Peak.join second ?_
  rfl

def specimen : Recipe := .short [16,23,0,1] true

def symbolBook := (simpleBook 64 [16,23,0,1] true).getD (.single 0)

theorem short_read (tail : Bits) : symbolBook.symbol.run (false::tail) = some (16,tail) := by
  have check : symbolBook.symbol.run [false] = some (16,[]) := by decide +kernel
  exact Grammar.run_append _ (accept_of_run check) tail

theorem specimen_read :
    (Bridge.describe 64 140).accepts (symbolBook,specimen) (specimen.emit 64) := by
  have existsBook : (simpleBook 64 [16,23,0,1] true).isSome = true := by decide +kernel
  obtain ⟨c,h⟩ := Option.isSome_iff_exists.mp existsBook
  have ok := fields_read (by decide) (by decide) h []
  rw [List.append_nil] at ok
  have visible : symbolBook = c := by rw [symbolBook,h];rfl
  rw [visible]
  apply accept_of_run
  simp only [specimen,Recipe.emit,Bridge.describe,Grammar.run_bind,Grammar.run_field,
    readLow_emit (by decide : 1 < 2^2),Option.bind_some,↓reduceIte,ok,
    show min 64 140 = 64 by decide,h,Grammar.requireSome,Grammar.run_pure]

theorem repeat_read {c : Code}
    (ok : (Bridge.describe 64 140).accepts (c,specimen) (specimen.emit 64))
    (k : Nat) (tail : Bits) :
    (group 64 140 k).run (emitGroup 64 (List.replicate k specimen) ++ tail) =
      some ((List.replicate k c,List.replicate k specimen),tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have step : emitGroup 64 (List.replicate (k+1) specimen) =
        specimen.emit 64 ++ emitGroup 64 (List.replicate k specimen) := by
      rw [List.replicate_succ];rfl
    rw [step,List.append_assoc,group,Grammar.run_bind,Grammar.run_append _ ok]
    simp only [Option.bind_some,Grammar.run_bind,ih,Grammar.run_pure,List.replicate_succ]

def packet (b : Bool) :=
  preludeBits ++ emitGroup (staticPart.layout.count b) (List.replicate 256 specimen)

def sample : Transfer :=
  ⟨staticPart,preludeBits,List.replicate 256 symbolBook,List.replicate 256 specimen⟩

theorem sharp :
    (scan false).run (packet false) = some (sample,[]) ∧ sample.growth = 2048 ∧
      sample.wire true = packet true ∧
      (packet true).length = (packet false).length + 2048 := by
  let p := sample
  have ok := specimen_read
  have header := prelude_read []
  rw [List.append_nil] at header
  have found : (scan false).run (packet false) = some (p,[]) := by
    apply separate.mpr
    refine ⟨accept_of_run header,_,rfl,?_⟩
    have h := repeat_read ok 256 []
    rw [List.append_nil] at h
    have s : staticPart.layout.count false = 64 := rfl
    have t : staticPart.layout.count true = 140 := rfl
    simp only [p,sample,Bool.not_false,s,t]
    exact h
  have growth : p.growth = 2048 := by
    change (List.replicate 256 specimen |>.map Recipe.slots).sum *
      (Layout.mk 0 0).extra = 2048
    rw [List.map_replicate,List.sum_replicate_nat]
    rfl
  refine ⟨found,growth,rfl,?_⟩
  have change := (Bridge.cost (properties found).1).1
  rw [growth] at change
  exact change

end RCompress.Brotli.Bridge.Extreme
