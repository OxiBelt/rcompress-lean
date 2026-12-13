import RCompress.Experiments.ChainWitness
import RCompress.Experiments.PeakStream
import RCompress.Formats.Brotli.InsertBlock

namespace RCompress.Brotli.Run.Extreme
open Wire Aux Uniform

def distance : Distances := ⟨3,120,true⟩
theorem room : 934 ≤ distance.alphabet := by decide +kernel
def distanceTree := book (good room)
def tables := Write.layout distance (.single 0) (.single 8) distanceTree

def setup := Encode.controls ⟨3,15⟩ ++ (leaf 256 0 ++ leaf 704 8)
def data := setup ++ wire
def frame := pack ((Limit.Peak.startWindow true).wire ++ (finalHeader 1 ++ data))

theorem allowed : distanceBookOK distance distanceTree = true := by
  have physical : distance.Physical := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have valid := prefix_limited (Grammar.run_append _ (sharpBoth room) [])
  apply (Bounded.accepted physical (by decide : 13 ≤ 63) valid).mpr
  rw [Bounded.last_live (good room).last (fill_book (good room)),size]
  decide +kernel

theorem openBits (bits : Bits) :
    (coding true).run (setup ++ bits) =
      (do let (d,r) ← (prefixCode distance.alphabet).run bits
          if distanceBookOK distance d then
            some (({},Write.layout distance (.single 0) (.single 8) d),r)
          else none) := by
  let tail : Grammar (Categories × Coding) := do
    let lit ← Grammar.many (prefixCode 256) 1
    let cmd ← Grammar.many (prefixCode 704) 1
    let ds ← Grammar.many (prefixCode distance.alphabet) 1
    if ds.all (distanceBookOK distance) then
      return ({},⟨distance,#[0],Array.replicate 64 0,Array.replicate 4 0,
        lit.toArray,cmd.toArray,ds.toArray⟩)
    else Grammar.reject
  have eq (xs : Bits) : (coding true).run (Encode.controls ⟨3,15⟩ ++ xs) = tail.run xs := rfl
  rw [setup,List.append_assoc,List.append_assoc,eq]
  simp only [tail,Grammar.many,Grammar.run_bind,Grammar.run_pure,Option.bind_eq_bind,
    Option.bind_some,leaf_read (by decide : 0 < 256),leaf_read (by decide : 8 < 704)]
  cases (prefixCode distance.alphabet).run bits with
  | none => rfl
  | some fields =>
    obtain ⟨d,r⟩ := fields
    simp only [Option.bind_some,List.all_cons,List.all_nil,Bool.and_true]
    split <;> rfl

theorem received : (coding true).accepts ({},tables) data := by
  apply accept_of_run
  have endAt : (prefixCode distance.alphabet).run wire = some (distanceTree,[]) := by
    simpa only [List.append_nil,distanceTree] using Grammar.run_append _ (sharpBoth room) []
  rw [data,openBits,endAt]
  simp [allowed,tables]

theorem one (e : Environment) :
    Body e tables {} {} 1 (({} : History).put [0]) [] := by
  have read : (plan e tables {} {} 1).accepts ⟨[0],none,{}⟩ [] := by
    apply accept_of_run
    have tag : (command tables {}).run [] = some ((⟨1,2,true⟩,{}),[]) := rfl
    have lit : (Brotli.literals e.context tables {} 0 0 [] 1).run [] =
        some (⟨{},0,0,[0]⟩,[]) := by
      change ((do
        let b ← Grammar.requireSome (tables.literal 0 (contextID e.context 0 0 0))
        let n ← b.symbol
        if n < 256 then Brotli.literals e.context tables {} (UInt8.ofNat n) 0 [UInt8.ofNat n] 0
        else Grammar.reject) : Grammar Inserted).run [] = _
      rw [Grammar.run_bind,tables,Write.literal_lookup];rfl
    simp only [plan,instruction,Grammar.run_bind,tag,Option.bind_some,gt_iff_lt,Nat.lt_irrefl,
      ↓reduceIte]
    rw [show History.prior {} 1 = 0 from rfl,show History.prior {} 2 = 0 from rfl,lit];rfl
  exact .command (by decide) read (show True from trivial) rfl (Nat.le_refl _) (.endBlock rfl)

theorem valid (ctx : ContextTables) (src : Sources) :
    Stream ctx src true frame [0] := by
  let w := Limit.Peak.startWindow true
  let e := environment ctx src w
  have win : (window true).accepts w w.wire := by
    apply accept_of_run
    simpa using window_read (w := w) (by unfold Window.Valid;decide : Window.Valid true ⟨25,true⟩) []
  have body : Compressed e {} 1 (({} : History).put [0]) data :=
    ⟨_,_,_,_,received,one e,(List.append_nil _).symm⟩
  exact ⟨_,_,_,_,win,.last (.block (final_ok (n := 1) (by decide) (by decide))
    (.commands body)),rfl,unpack_pack _⟩

end RCompress.Brotli.Run.Extreme
