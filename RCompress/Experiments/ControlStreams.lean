import RCompress.Experiments.ChainControls

namespace RCompress.Brotli.Run.Extreme.Controls
open Wire Aux Limit.Peak Encode PrefixCode

variable {t : Target}

theorem upper {r s : Repetition} {ops : List Op} {xs : List Nat} (exec : Expands r ops xs s) :
    Supported tree ops := by
  induction exec with
  | nil => simp [Supported]
  | @cons r t a ops xs legal _ _ ih =>
    unfold Supported at *
    rw [List.forall_mem_cons]
    refine ⟨?_,ih⟩
    by_cases lt : a.symbol < 16
    · exact ((Limit.Peak.active.2 _ 5).mp (entriesOk.2.2.2.2.2 _ lt)).1
    apply ((Limit.Peak.active.2 _ 2).mp _).1
    have hi := legal.1
    rcases (by omega : a.symbol = 16 ∨ a.symbol = 17) with eq|eq <;> rw [eq] <;> decide +kernel

def Target.codes (t : Target) : Write.Book :=
  ⟨witness 0 entries tree t.program,PrefixCode.word .shorterFirst t.widths⟩

def Target.library (t : Target) : Books :=
  ⟨.singleton 256 0,t.codes,.singleton config.params.alphabet 0⟩

theorem commandOn (ok : Ready t) : width t.widths 8 = t.value := by
  rw [width,Target.widths,List.singleton_append,List.getElem?_cons_succ,
    List.getElem?_append_left (by rw [List.length_replicate];have := ok.long;omega)]
  have le := ok.long
  simp [show 7 < t.copies by omega]

theorem send (ok : Ready t) : Sends config.params t.library [packet] := by
  obtain ⟨_,valid⟩ := run ok
  have code := transmit (o := ⟨0,entries,0⟩) ok.fits (by decide)
    Limit.Peak.active.1 (upper valid) valid
  refine ⟨Write.singleBook (by decide) ?_,⟨_,code,?_⟩,Write.singleBook (by decide) ?_⟩
  · exact fun _ got => (List.mem_singleton.mp (show _ ∈ [0] from got))
  · intro i hit
    have eq : i = 8 := List.mem_singleton.mp (show _ ∈ [8] from hit)
    subst i
    exact ⟨show 0 < width t.widths 8 by rw [commandOn ok];exact ok.positive,rfl⟩
  · intro i hit
    exact False.elim (List.not_mem_nil (show i ∈ ([] : List Nat) from hit))

def Target.bytes (t : Target) := emit 16 config 1 t.library [packet]

theorem stream (ok : Ready t) (ctx : ContextTables) (src : Sources) :
    Stream ctx src false t.bytes [0] :=
  Encode.stream (mode := config) (w := 16) (n := 2) ⟨by decide,by decide⟩
    (.literals (by decide : 0 < ([0] : Bytes).length)) (by decide) (Limit.Peak.legal config) (send ok) ctx src

end RCompress.Brotli.Run.Extreme.Controls
