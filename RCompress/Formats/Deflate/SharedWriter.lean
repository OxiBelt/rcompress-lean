import RCompress.Formats.Deflate.SharedBlocks

namespace RCompress.Deflate.Split.Shared

def solve (a : Cut.Grid) (slots depth span : Nat) (actions : List Reprice.Policy) :=
  let x := index a.data slots depth
  Cut.solve (graph x a actions span) a.stop

def compress (slots depth w span : Nat) (actions : List Reprice.Policy) (h xs : Bytes) :=
  pick xs (solve (Cut.grid w h xs) slots depth span actions)

variable {xs : Bytes} {k : Nat}

theorem selected (slots depth w span : Nat) (actions : List Reprice.Policy) (h xs : Bytes) :
    let best := solve (Cut.grid w h xs) slots depth span actions
    Stream .complete 32768 h xs (compress slots depth w span actions h xs) ∧
    (compress slots depth w span actions h xs).length =
      min ((best.cost+7)/8) (store xs).length := by
  let a := Cut.grid w h xs
  let x := index a.data slots depth
  have valid := sound (x := x) (actions := actions) (span := span) w h xs rfl
  obtain ⟨ok,eq⟩ := path_wire valid (Cut.solved _ a.stop).path (Nat.succ_pos _)
  rw [Cut.last] at ok
  have stored : (store xs).length = Training.storeSize xs.length := store_size _
  change Stream .complete 32768 h xs (pick xs (Cut.solve (graph x a actions span) a.stop)) ∧
    (pick xs (Cut.solve (graph x a actions span) a.stop)).length =
      min (((Cut.solve (graph x a actions span) a.stop).cost+7)/8) (store xs).length
  rw [pick,← stored]
  split
  next small => exact ⟨ok,eq.trans (Nat.min_eq_left (Nat.le_of_lt small)).symm⟩
  next big => exact ⟨store_valid ..,(Nat.min_eq_right (Nat.le_of_not_gt big)).symm⟩

theorem minimum (slots depth w span : Nat) (actions : List Reprice.Policy) (h xs : Bytes)
    (alternative : Cut.Label Piece)
    (candidate : let a := Cut.grid w h xs
                 Cut.Path (graph (index a.data slots depth) a actions span) a.stop alternative) :
    (compress slots depth w span actions h xs).length ≤ (wire alternative).length := by
  let a := Cut.grid w h xs
  let x := index a.data slots depth
  have valid := sound (x := x) (actions := actions) (span := span) w h xs rfl
  have eq := (path_wire valid candidate (Nat.succ_pos _)).2
  have best := (Cut.solved _ _).least _ candidate
  have le : (solve (Cut.grid w h xs) slots depth span actions).cost ≤ alternative.cost := best
  rw [(selected ..).2,eq]
  exact Nat.le_trans (Nat.min_le_left ..) (Nat.div_le_div_right (Nat.add_le_add_right le 7))

def gzip (slots depth w span : Nat) (actions : List Reprice.Policy) (xs : Bytes) :=
  Gzip.wrap {} xs (compress slots depth w span actions [] xs)

def zlib (slots depth w span : Nat) (actions : List Reprice.Policy) (preset : Option Bytes)
    (xs : Bytes) :=
  Zlib.wrap preset 2 xs (compress slots depth w span actions (preset.getD []) xs)

theorem roundtrip (slots depth w span : Nat) (actions : List Reprice.Policy)
    (le : xs.length ≤ k) :
    inflate k (compress slots depth w span actions [] xs) = some xs :=
  inflate_iff.mpr ⟨le,(selected ..).1⟩

theorem gzip_ok (slots depth w span : Nat) (actions : List Reprice.Policy)
    (le : xs.length ≤ k) : Gzip.decode k (gzip slots depth w span actions xs) = some xs :=
  Gzip.decode_iff.mpr ⟨le,(Gzip.wrap_spec Gzip.default_valid (selected ..).1).file⟩

theorem zlib_ok (slots depth w span : Nat) (actions : List Reprice.Policy)
    (preset : Option Bytes) (le : xs.length ≤ k) :
    Zlib.decode preset k (zlib slots depth w span actions preset xs) = some xs :=
  Zlib.decode_iff.mpr ⟨le,Zlib.wrap_valid _ (selected ..).1⟩

end RCompress.Deflate.Split.Shared
