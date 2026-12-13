import RCompress.Cost.CutoffWork

namespace RCompress.Brotli.Peak
open Wire Uniform Resume

def fringe := parameters 4
def fringeBook : Coding := ⟨fringe,#[0],Array.replicate 64 0,Array.replicate 4 0,
  #[.single 65],#[.single 136],#[.single 459]⟩

def fringeCodes := settings 4 ++ leaf 256 65 ++ leaf 704 136 ++ leaf fringe.alphabet 459
def whole := Window.wire ⟨30,true⟩ ++ (finalHeader 1 ++ (fringeCodes ++ []))
def witness := pack whole

theorem limits :
    fringe.cutoff 63 = 972 ∧ fringe.cutoff 31 = 460 ∧
    (List.range' 455 6).map (fun i => fringe.fromExtra i (2^(fringe.bits i)-1)) =
      [1610612736,2147483641,2147483642,2147483643,2147483644,2147483645] := by decide +kernel

theorem spelling : witness = [17,94,0,0,96,130,8,10,68,98,57] := by decide +kernel

theorem header_ok : (coding true).accepts ({},fringeBook) fringeCodes ∧ Narrow.Safe fringeBook := by
  have hit : (Bounded.codingAt 31 true).run fringeCodes = some (({},fringeBook),[]) := by rfl
  obtain ⟨yes,ok⟩ := (Narrow.coding_iff ..).mp hit
  exact ⟨accept_of_run yes,ok⟩

theorem boundary (ctx : ContextTables) (src : Sources) :
    Narrow.decode ctx src true 1 witness = some [65] := by
  let w := Window.mk 30 true
  have start : (window true).accepts w w.wire := by
    have ok := window_read (shared := true) (w := w) ⟨by decide,by exact ⟨rfl,by decide⟩⟩ []
    rw [List.append_nil] at ok
    exact accept_of_run ok
  let e := environment ctx src w
  let h := ({} : History).put [65]
  let op : Instruction := ⟨[65],none,{}⟩
  have planOk : (plan e fringeBook {} {} 1).accepts op [] := by apply accept_of_run;rfl
  have last (pos : Nat) : Narrow.profile.Path pos (.body e {} true fringeBook {} 1) h [] := by
    have done : Narrow.profile.Path pos (.body e h true fringeBook {} 0) h [] :=
      .move (.close rfl) True.intro .stop
    exact .move (.issue (by decide) planOk (show True from trivial) rfl (Nat.le_refl _))
      True.intro done
  refine Profile.decode_iff.mpr ⟨Nat.le_refl _,h,whole,?_,rfl,unpack_pack _⟩
  exact .move (.init start) ((Narrow.cap w).mpr (by decide))
    (.move (.head (final_ok (by decide : 0 < 1) (by decide))) True.intro
      (.move (.codes header_ok.1) header_ok.2 (last _)))

end RCompress.Brotli.Peak
