import RCompress.Formats.Zstd.Templates.Schedule.CandidatePatch

namespace RCompress.Zstd.Templates.Schedule
open Huffman

structure Ledger where
  base : Ticket := {}
  rows : Rows := Array.replicate 241 {}
  count : Nat := 0

def Ledger.view (l : Ledger) : Profile := ⟨l.base,get l.rows⟩

def global (fallback : Ticket) (edits : List (Origin × Ticket)) : Ticket :=
  edits.foldr (fun (a,t) current =>
    let fee := charge none a
    prefer current (if fee ≤ t.saved then {t with saved := t.saved-fee} else fallback)) fallback

theorem global_eq (f : Profile) (j : Job) (n : Nat) :
    global f.common (changes f j n) = choose f j n (active j) := by
  simp only [global,changes,List.foldr_map,choose,buy]

def advance (l : Ledger) (j : Job) : Ledger :=
  let edits := changes l.view j l.count
  ⟨global l.base edits,patch l.rows edits,l.count+1⟩

theorem next_view {l : Ledger} (full : l.rows.size = 241) (j : Job) :
    (advance l j).view = update l.view j l.count := by
  have h := global_eq l.view j l.count
  change global l.base _ = _ at h
  unfold Ledger.view advance
  simp only [h]
  congr 1
  funext a
  exact lookup full _ _ a

def loop (js : List Job) : Ledger := js.reverse.foldl advance {}

theorem nil : (loop []).view = empty := by
  have eq : get (Array.replicate 241 {}) = fun _ => {} := by
    funext a
    simp [get,a.isLt]
  exact congrArg (Profile.mk {}) eq

theorem loop_cons (j : Job) (js : List Job) :
    loop (j::js) = advance (loop js) j := by simp [loop]

theorem correct (js : List Job) :
    (loop js).rows.size = 241 ∧ (loop js).count = js.length ∧ (loop js).view = solve js := by
  induction js with
  | nil => exact ⟨Array.size_replicate,rfl,nil⟩
  | cons j js ih =>
    obtain ⟨cap,n,view⟩ := ih
    rw [loop_cons,next_view cap,n,view,solve]
    simp [advance,patch_size,cap,n]

end RCompress.Zstd.Templates.Schedule
