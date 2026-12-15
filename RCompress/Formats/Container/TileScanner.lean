import RCompress.Formats.Container.TileCodec

namespace RCompress.Container.Tiles.Scanner

def bytes : Tile → Bytes
  | none => [0]
  | some false => [3,2,0,0]
  | some true => [3,2,0,1]

def raw (ts : Word) := ts.flatMap bytes

theorem spell (t : Tile) : Chunk.put (piece t) = bytes t := by
  rcases t with _|(_|_) <;> decide +kernel

theorem emitted (c : Convention) (ts : Word) :
    initial c ts = initial c [] ++ raw ts := by
  simp only [initial,Frame.put,source,List.flatMap_map,List.flatMap_cons,List.map_nil,
    List.flatMap_nil,List.append_nil,List.append_assoc,List.cons_append,spell,raw]

theorem length (ts : Word) : (raw ts).length = span ts := by
  have a := equal_length .main ts
  rw [emitted,List.length_append,equal_length] at a
  simp [span] at a
  exact a

theorem credit (ts : Word) : ts.length ≤ (raw ts).length := by
  rw [length]
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    cases t <;> rw [span,List.length_cons] <;> omega

def pull : Bytes → Option (Tile × Bytes)
  | [] => none
  | x::xs =>
    if x = 0 then some (none,xs)
    else
      match xs with
      | a::b::d::ys =>
        if x = 3 ∧ a = 2 ∧ b = 0 ∧ d = 0 then some (some false,ys)
        else if x = 3 ∧ a = 2 ∧ b = 0 ∧ d = 1 then some (some true,ys)
        else none
      | _ => none

theorem first (t : Tile) (xs : Bytes) :
    pull (bytes t ++ xs) = some (t,xs) := by
  rcases t with _|(_|_) <;> rfl

theorem identified {t : Tile} {xs rest : Bytes} (hit : pull xs = some (t,rest)) :
    xs = bytes t ++ rest := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    unfold pull at hit
    dsimp only at hit
    split at hit
    next eq => cases hit;subst x;rfl
    next =>
      split at hit
      next a b d ys =>
        split at hit
        next eq => obtain ⟨rfl,rfl,rfl,rfl⟩ := eq;cases hit;rfl
        next =>
          split at hit
          next eq => obtain ⟨rfl,rfl,rfl,rfl⟩ := eq;cases hit;rfl
          next => contradiction
      next => contradiction

end RCompress.Container.Tiles.Scanner

namespace RCompress.Container.Tiles.Scanner

variable {α : Type}

def walk (f : α → Tile → Option α) : Nat → α → Bytes → Option α
  | _, z, [] => some z
  | 0, _, _::_ => none
  | fuel+1, z, x::xs => do
    let (t,rest) ← pull (x::xs)
    let y ← f z t
    walk f fuel y rest

theorem accepts (f : α → Tile → Option α) (z : α) (ts : Word) {fuel : Nat}
    (ok : ts.length ≤ fuel) :
    walk f fuel z (raw ts) = ts.foldlM f z := by
  induction ts generalizing z fuel with
  | nil => cases fuel <;> rfl
  | cons t ts ih =>
    cases fuel with
    | zero => simp at ok
    | succ fuel =>
      have step := first t (raw ts)
      have next : ts.length ≤ fuel := by simpa using ok
      have emit : raw (t::ts) = bytes t ++ raw ts := rfl
      rw [emit,List.foldlM_cons]
      generalize eq : bytes t ++ raw ts = input at *
      cases input with
      | nil => contradiction
      | cons x xs =>
        rw [walk,step]
        simp only [Option.bind_eq_bind,Option.bind_some]
        cases hit : f z t with
        | none => rfl
        | some r => exact ih r next

theorem sound (f : α → Tile → Option α) {z y : α} {xs : Bytes} {fuel : Nat}
    (ok : walk f fuel z xs = some y) :
    ∃ ts : Word, ts.length ≤ fuel ∧ raw ts = xs ∧ ts.foldlM f z = some y := by
  induction fuel generalizing xs z with
  | zero =>
    cases xs with
    | nil => exact ⟨[],Nat.zero_le _,rfl,ok⟩
    | cons => contradiction
  | succ fuel ih =>
    cases xs with
    | nil => exact ⟨[],Nat.zero_le _,rfl,ok⟩
    | cons x xs =>
      rw [walk] at ok
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨⟨t,rest⟩,hit,u,ready,go⟩ := ok
      obtain ⟨ts,sz,e,done⟩ := ih go
      refine ⟨t::ts,Nat.succ_le_succ sz,?_,?_⟩
      · change bytes t ++ raw ts = _
        rw [e,← identified hit]
      · rw [List.foldlM_cons,ready];exact done

theorem exact (f : α → Tile → Option α) (fuel : Nat) (z y : α) (xs : Bytes) :
    walk f fuel z xs = some y ↔
      ∃ ts : Word, ts.length ≤ fuel ∧ raw ts = xs ∧ ts.foldlM f z = some y := by
  refine ⟨sound f,?_⟩
  rintro ⟨ts,sz,rfl,done⟩
  rw [accepts f z ts sz,done]

end RCompress.Container.Tiles.Scanner

namespace RCompress.Container.Tiles.Scanner

variable {α : Type}

def run (c : Convention) (f : α → Tile → Option α) (z : α) (xs : Bytes) :=
  let h := initial c []
  if xs.take h.length = h then
    walk f (xs.length-h.length) z (xs.drop h.length)
  else none

theorem intro_bytes (c : Convention) (f : α → Tile → Option α) (z : α) (ts : Word) :
    run c f z (initial c ts) = ts.foldlM f z := by
  rw [emitted c ts,run]
  simp only [List.take_left,List.drop_left,List.length_append,Nat.add_sub_cancel_left,
    ↓reduceIte,accepts f z ts (credit ts)]

theorem result (c : Convention) (f : α → Tile → Option α) (z : α) (xs : Bytes) :
    run c f z xs = (Codec.reference c xs).bind (fun ts => ts.foldlM f z) := by
  cases hit : Codec.reference c xs with
  | some ts =>
    rw [← (Codec.language ..).mp hit,intro_bytes];rfl
  | none =>
    rw [Option.bind_none,run]
    split
    next seen =>
      cases go : walk f (xs.length - (initial c []).length) z
          (xs.drop (initial c []).length) with
      | none => rfl
      | some y =>
        obtain ⟨ts,_,tail,_⟩ := sound f go
        have valid : initial c ts = xs := by
          rw [emitted,tail]
          exact (congrArg (· ++ xs.drop (initial c []).length) seen.symm).trans
            (List.take_append_drop ..)
        rw [← valid,Codec.written] at hit
        contradiction
    next => rfl

def collect (ts : Word) (t : Tile) := some (t::ts)

def read (c : Convention) (xs : Bytes) :=
  (run c collect [] xs).map List.reverse

theorem materialize (ts start : Word) :
    ts.foldlM collect start = some (ts.reverse++start) := by
  induction ts generalizing start with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldlM_cons,collect,Option.bind_eq_bind,Option.bind_some,ih]
    simp

theorem reference (c : Convention) (xs : Bytes) : read c xs = Codec.reference c xs := by
  rw [read,result]
  cases Codec.reference c xs <;> simp [materialize]

end RCompress.Container.Tiles.Scanner
