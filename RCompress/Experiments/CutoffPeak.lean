import RCompress.Formats.Brotli.NarrowProfile
import RCompress.Experiments.CollapsePeak
import RCompress.Formats.Brotli.Fill

namespace RCompress.Brotli.Peak
open Wire Uniform Run.Collapse

def parameters (direct : Nat) : Distances := ⟨3,8*direct,true⟩
def settings (direct : Nat) := List.replicate 3 false ++ low 2 3 ++ low 4 direct ++ List.replicate 4 false
def proposal (direct depth : Nat) :=
  settings direct ++ leaf 256 65 ++ leaf 704 (tagOf (fillCommand 1)) ++ directHeader depth
def sample (wbits direct depth : Nat) : Bytes :=
  let data := proposal direct depth ++ tailOf (fillCommand 1)
  pack (Window.wire ⟨wbits,true⟩ ++ (finalHeader 1 ++ data))

def highest := parameters 15
def byteBook : Coding := ⟨highest,#[0],Array.replicate 64 0,Array.replicate 4 0,
  #[.single 65],#[.single (tagOf (fillCommand 1))],#[.regular (directAlphabet 10 (by decide))]⟩

theorem codes : (coding true).accepts ({},byteBook) (proposal 15 10) := by
  apply accept_of_run
  rw [Bounded.wide_eq]
  rfl

theorem bits : sample 30 15 10 = [17,94,0,0,224,135,8,10,68,6,0,64,0,0] := by decide +kernel

theorem payload (e : Environment) :
    Body e byteBook {} {} 1 (({} : History).put [65]) (tailOf (fillCommand 1)) := by
  let op : Instruction := ⟨[65],none,{}⟩
  let next := ({} : History).put op.literals
  have planOk : (plan e byteBook {} {} 1).accepts op (tailOf (fillCommand 1)) := by
    apply accept_of_run
    rfl
  have done : Body e byteBook op.categories next
      (1-(next.bytes.size-({} : History).bytes.size)) next [] := .endBlock rfl
  exact List.append_nil (tailOf (fillCommand 1)) ▸
    Body.command (by decide : 0 < 1) planOk (show True from trivial) rfl (Nat.le_refl _) done

theorem full (ctx : ContextTables) (src : Sources) :
    Stream ctx src true (sample 30 15 10) [65] := by
  let w := Window.mk 30 true
  have start : (window true).accepts w w.wire := by
    have ok := window_read (shared := true) (w := w) ⟨by decide,by exact ⟨rfl,by decide⟩⟩ []
    rw [List.append_nil] at ok
    exact accept_of_run ok
  let e := environment ctx src w
  exact ⟨w,_,_,_,start,.last (.block (final_ok (by decide : 0 < 1) (by decide))
    (.commands ⟨_,_,_,_,codes,payload e,rfl⟩)),rfl,unpack_pack _⟩

theorem narrow : ¬ Narrow.Safe byteBook := by
  intro ok
  have high : 1023 < 2^10 := by decide
  have invalid := ok (.regular (directAlphabet 10 (by decide))) (by simp [byteBook]) 1023
    high rfl (by decide)
  revert invalid
  decide +kernel

set_option maxRecDepth 4096 in
theorem decision (ctx : ContextTables) (src : Sources) :
    Narrow.classify ctx src 1 (sample 30 15 10) = .outside [65] := by
  have yes : decode ctx src true 1 (sample 30 15 10) = some [65] :=
    decode_iff.mpr ⟨Nat.le_refl _,full ctx src⟩
  have no : Narrow.decode ctx src true 1 (sample 30 15 10) = none := by
    unfold Narrow.decode Resume.Profile.decode Resume.Profile.feed
    rw [bits]
    let data := unpack [17,94,0,0,224,135,8,10,68,6,0,64,0,0]
    let e := environment ctx src ⟨30,true⟩
    let u := Resume.Stage.head e {}
    let v := Resume.Stage.payload e {} true (.coded 1)
    let p := Narrow.profile
    have first : p.next (.start ctx src true) data = some (u,data.drop 14) := by rfl
    have second : p.next u (data.drop 14) = some (v,data.drop 34) := by rfl
    have stop : p.next v (data.drop 34) = none := by rfl
    change (p.visit 1 (.start ctx src true) data).finish = none
    rw [Resume.Profile.advance first,ite_eq_left (by exact ⟨Nat.zero_le _,rfl⟩),
      Resume.Profile.advance second,ite_eq_left (by exact ⟨Nat.le_refl _,rfl⟩),
      Resume.Profile.pause stop]
    rfl
  rw [Narrow.classify,no,yes]

end RCompress.Brotli.Peak
