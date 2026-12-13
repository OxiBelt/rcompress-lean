import RCompress.Algorithms.Freeze

namespace RCompress.Brotli.Encode

def confirms (n : Nat) (b : Write.Book) (events : List Nat) :=
  match (prefixCode n).run b.bits with
  | some (c,[]) => events.all (fun i => c.symbol.run (b.word i) == some (i,[]))
  | _ => false

theorem confirms_iff {n : Nat} {b : Write.Book} {events : List Nat} :
    confirms n b events ↔ b.Sends n events := by
  constructor
  · unfold confirms
    split
    next code hit =>
      intro checks
      refine ⟨code,accept_of_run hit,fun i used => ?_⟩
      have got := List.all_eq_true.mp checks i used
      simpa [Code.exact,Write.Book.Agrees] using got
    next => simp
  · rintro ⟨code,read,ok⟩
    have hit := (prefixCode n).run_append read []
    rw [List.append_nil] at hit
    rw [confirms,hit]
    exact List.all_eq_true.mpr (fun i used => by
      obtain ⟨live,equal⟩ := ok i used
      simp [Code.exact,live,equal])

def checked (n : Nat) (e : Write.Train.Entry) (xs : List Nat) :=
  confirms n e.book xs && e.data == Write.Train.cost e.book xs

theorem checked_iff {n : Nat} {e : Write.Train.Entry} {events : List Nat} :
    checked n e events ↔ Write.Train.Rated n events e := by
  simp [checked,confirms_iff,Write.Train.Rated]

end RCompress.Brotli.Encode
