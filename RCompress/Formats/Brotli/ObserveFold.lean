import RCompress.Formats.Brotli.ObserveStream

namespace RCompress.Brotli.Observe
open Wire Resize

/-- An independent client retaining the complete ordered trace. -/
def log (t : ContextTables) (d : Sources) (shared : Bool) (k : Nat) (xs : Bytes) :=
  gather (fun _ rev s => s::rev) [] t d shared k xs

variable {σ : Type}

def replay (push : Window → σ → Site → σ) (seed : σ) (m : Measurement (List Site)) :
    Measurement σ :=
  ⟨m.source,m.state.reverse.foldl (push m.source) seed,m.leading,m.decoded⟩

theorem reverse (ss : List Site) :
    ss.foldl (fun rev s => s::rev) [] = ss.reverse := by
  simp

theorem fused (push : Window → σ → Site → σ) (seed : σ) (t : ContextTables) (d : Sources)
    (shared : Bool) (k : Nat) (xs : Bytes) :
    gather push seed t d shared k xs =
      (log t d shared k xs).map (replay push seed) := by
  cases hit : log t d shared k xs with
  | none =>
    have absent := output (fun _ rev s => s::rev) ([] : List Site) t d shared k xs
    unfold log at hit
    rw [hit,Option.map_none,← output push seed] at absent
    cases eq : gather push seed t d shared k xs with
    | none => rfl
    | some m => rw [eq] at absent;contradiction
  | some m =>
    obtain ⟨win,limit,h,bs,ss,mark,tr,rfl,bytes,state,start⟩ :=
      recover (fun _ rev s => s::rev) [] hit
    rw [bytes,Array.length_toList] at limit
    rw [compute push seed win tr limit,Option.map_some,replay,state,reverse,List.reverse_reverse,
      bytes,start]

end RCompress.Brotli.Observe
