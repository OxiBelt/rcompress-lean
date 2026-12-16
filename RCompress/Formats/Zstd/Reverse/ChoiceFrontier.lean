import RCompress.Formats.Zstd.Joint.ContextSolver
import RCompress.Formats.Zstd.Reverse.ChoiceSearch
import RCompress.Formats.Zstd.Joint.ResidualSpace
import RCompress.Algorithms.Waves.SearchSpace

namespace RCompress.Zstd.Backward.Search
open LZ Wave Wave.Joint RCompress.Zstd.Joined.Stored

abbrev Cell := Row State Nat

theorem distances {xs : List Tagged} {h v : Bytes} {cap : Nat}
    (src : Expands Group.limits h (tokens xs) v) (room : Rebase.required (tokens xs) ≤ cap) :
    Construct.allowed (· ∈ LZ.through cap) xs := by
  induction xs generalizing h v with
  | nil => exact fun _ hit => by contradiction
  | cons x xs ih =>
    obtain ⟨t,tag⟩ := x
    change Expands Group.limits h (t::tokens xs) _ at src
    obtain ⟨_,_,head,tail,_⟩ := expands_cons.mp src
    change Rebase.required (t::tokens xs) ≤ cap at room
    rw [Construct.allowed,List.forall_mem_cons]
    cases t with
    | lit b => exact ⟨trivial,ih tail room⟩
    | copy d n =>
      rw [Rebase.required,Nat.max_le] at room
      exact ⟨LZ.mem_through.mpr ⟨head.2.2.1,room.1⟩,ih tail room.2⟩

theorem nonempty {u : Bool} {n : Nat} {r : Repeats} {ts : List Token} {e : Ledger}
    (enc : (tariff u n r).Encodes ts e) : e.state.need.isSome := by
  cases enc with
  | empty => rfl
  | cons _ hit => exact (admitted.mp hit).2.2

def possible (u : Bool) (i n cap : Nat) : List State :=
  (Joint.cross (Compact.labels u i n) (Backward.Alphabet.menu (LZ.through cap))).map
    fun z => ⟨z.1,some z.2⟩

variable {u : Bool} {a : Graph} {i w cap : Nat} {r : Repeats} {x : Cell}

theorem membership (src : Compact.Law.SoundRoutes a) (inside : i ≤ a.input.size)
    (live : Viable (tariff u a.input.size r) a w cap i x) :
    x.code.state ∈ possible u i (a.input.size-i) cap := by
  have pathOK := src _ _ live.1
  have fit : (LZ.remaining a.input i).length ≤ a.input.size := by
    rw [remaining_length];omega
  have eq := (ledger pathOK fit live.2.2.1).1
  rw [remaining_length,Nat.sub_sub_self inside] at eq
  have labels := Compact.includes u i (Joint.path live).1
  have tags := (recover live.2.2.1).1
  have covers := distances (xs := path x.tokens x.code) (h := LZ.before a.input i)
    (v := LZ.remaining a.input i) (cap := cap) (by rw [tags];exact pathOK)
    (by rw [tags];exact live.2.1)
  obtain ⟨⟨q,k⟩,hit⟩ := Option.isSome_iff_exists.mp (nonempty live.2.2.1)
  have used := (recover live.2.2.1).2.2.symm.trans hit
  rw [eq,place,tags,used]
  exact List.mem_map.mpr ⟨_,Joint.member labels (inMenu covers used),rfl⟩

def storage (u : Bool) (i n w cap : Nat) :=
  (Compact.countKeys u i n * Backward.Alphabet.bound cap) * ((n+1)*w)

theorem rows (src : Compact.Law.SoundRoutes a) (inside : i ≤ a.input.size)
    (wide : 0 < w) {xs : List Cell}
    (ok : (Row.order State Nat).Frontier (Viable (tariff u a.input.size r) a w cap i) xs) :
    xs.length ≤ storage u i (a.input.size-i) w cap := by
  have le := Joint.profiles (states := possible u i (a.input.size-i) cap) ok wide (by
    intro y seen
    exact membership src inside (ok.valid y seen))
  rw [possible,List.length_map,Joint.cross_size,Compact.capacity,Compact.computed,
    Backward.Alphabet.size,LZ.through,List.length_range'] at le
  exact le

end RCompress.Zstd.Backward.Search
