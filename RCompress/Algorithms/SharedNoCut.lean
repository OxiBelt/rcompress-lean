import RCompress.Algorithms.SharedSolo

namespace RCompress.Deflate.Cache
open LZ

theorem empty (source : Training.Source) : source.tokens [] [] = [] := by
  have ok := source.valid [] []
  cases h : source.tokens [] [] with
  | nil => rfl
  | cons =>
    rw [h] at ok
    have := ok.progress
    contradiction

def compete (s : Tail) (current : Nat × Choice) :=
  let fresh := hold (.new (fastOffer s []))
  if current.1 ≤ fresh.1 then current else fresh

theorem repeated (s : Tail) (current : Nat × Choice) :
    compete s (compete s current) = compete s current := by
  simp only [compete];split <;> simp_all

theorem keep (s : Tail) (prior : Nat × Choice) (menu : List Training.Source) :
    menu.foldl (improve s []) (compete s prior) = compete s prior := by
  induction menu with
  | nil => rfl
  | cons head tail ih =>
    have step : improve s [] (compete s prior) head = compete s prior := by
      rw [improve,empty]
      exact repeated ..
    rw [List.foldl_cons,step,ih]

def noCut (v : Bind.View) :=
  write v.tokens (compete (stats v.tokens) (hold (.old v.raw))).2

theorem settled (v : Bind.View) (source : Training.Source) (rest : List Training.Source) :
    solve (source::rest) v 0 [] v.tokens = noCut v := by
  have first : improve (stats v.tokens) [] (hold (seed (stats v.tokens) v 0)) source =
      compete (stats v.tokens) (hold (.old v.raw)) := by
    rw [improve,empty];rfl
  rw [solve,List.foldl_cons,first,keep];rfl

def choose (menu : List Training.Source) (v : Bind.View) :=
  if menu.isEmpty then solo v else
  let i := Credit.stop limits v.tokens
  if i = 0 then noCut v else
    match Live.expand Tape.splitEngine 32768 v.history Refresh.limit (v.tokens.take i) with
    | none => Detach.chooseRaw v
    | some xs => solve menu v i xs (v.tokens.drop i)

variable {dict : Option Bytes} {k : Nat} {bs x : Bytes} {v : Bind.View}

theorem chosen (ok : Bind.Source dict k bs v x) (menu : List Training.Source) :
    choose menu v = Refresh.pick menu v := by
  cases menu with
  | nil => exact choice ok []
  | cons head rest =>
    rw [← equivalent ok _,optimized,choose]
    simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte]
    split
    next e =>
      have ready : Live.expand Tape.splitEngine 32768 v.history Refresh.limit [] = some [] :=
        Live.expand_iff.mpr ⟨.nil _,Nat.zero_le _⟩
      simp only [e,List.take_zero,List.drop_zero,ready,settled]
    next => rfl

def compress (options : List Training.Source) (dict : Option Bytes) (refill k : Nat) (bs : Bytes) :=
  (Bind.read dict refill k bs).map fun v => Repack.gFrame v.info (choose options v)

theorem result (options : List Training.Source) (dict : Option Bytes) (refill k : Nat) (bs : Bytes) :
    compress options dict refill k bs = Refresh.gzip options dict refill k bs := by
  rw [compress,Refresh.gzip]
  cases h : Bind.read dict refill k bs with
  | none => rfl
  | some s =>
    obtain ⟨_,valid⟩ := Bind.read_iff.mp h
    rw [Option.map_some,Option.map_some,chosen valid]

end RCompress.Deflate.Cache
