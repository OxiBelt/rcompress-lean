import RCompress.Cost.ReadyBody

namespace RCompress.Brotli.Micro.Space
open Wire Rolling

variable {k q : Nat} {u v : State} {bs r : Bits} {e : Environment}
  {b : Bank} {last : Bool} {n : Nat}

def simple : State → Prop
  | .body _ _ _ _ _ (_+1) => False
  | _ => True

theorem same (ok : simple u) (wide : allowed u) (clean : Clean bs (.outer u))
    (got : read u bs = some (v,r)) : allowed v ∧ v.pending = u.pending := by
  cases u with
  | start ctx src ext =>
    obtain ⟨⟨w,_⟩,windowHit,eq⟩ := Option.map_eq_some_iff.mp got
    cases eq
    have lo := (window_valid windowHit).1
    have req := Nat.pow_le_pow_right (by decide : 0 < 2) lo
    refine ⟨?_,rfl⟩
    change 2 ≤ 2^w.bits-16
    omega
  | done => contradiction
  | head =>
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp got
    cases eq;exact ⟨wide,rfl⟩
  | body e b f c s n =>
    cases n with
    | succ => contradiction
    | zero =>
      rw [Rolling.read,Rolling.command,ite_eq_left rfl] at got
      split at got
      · cases got;exact after e b f wide
      · contradiction
  | payload e b f kind =>
    cases kind with
    | done => cases got;exact after e b f wide
    | metadata =>
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp got
      cases eq;exact after e b f wide
    | coded =>
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp got
      cases eq;exact ⟨wide,rfl⟩
    | raw n =>
      obtain ⟨⟨xs,r⟩,parsed,eq⟩ := Option.map_eq_some_iff.mp got
      cases eq
      obtain ⟨_,⟨size,rfl⟩,equal⟩ := (Grammar.run_iff ..).mp parsed
      have len := congrArg List.length equal
      simp only [List.length_append,unpack_length] at len
      change n = 0 ∨ bs.length < 8 at clean
      have empty := List.length_eq_zero_iff.mp (show xs.length = 0 by omega)
      rw [empty,show b.add [] = b by simp [Bank.add]]
      exact after e b f wide

theorem other (ok : simple u) (fits : Fits q (.outer u)) (clean : Clean bs (.outer u)) :
    Safe q (existing q (.pending (baseline k u bs))) := by
  rw [baseline]
  split
  · exact ⟨fits,clean⟩
  next v r hit =>
    split
    · obtain ⟨wide,eq⟩ := same ok fits.1 clean hit
      refine kick_ok ?_ ?_ _
      · exact wide
      · change v.pending.size ≤ q
        rw [eq];exact Nat.le_of_lt fits.2
    · exact ⟨fits,clean⟩

theorem rawSafe (wide : 2 ≤ e.window) (short : b.tape.out.size < q) (k n : Nat) (bs : Bits) :
    Safe q (raw k q e b last n bs) := by
  dsimp only [raw];split
  next empty =>
    apply other (u := .payload e b last (.raw n)) trivial ⟨wide,short⟩
    change n = 0 ∨ bs.length < 8
    rw [room] at empty;omega
  next enough =>
    split
    · trivial
    next xs r got =>
      obtain ⟨_,⟨len,_⟩,_⟩ := (Grammar.run_iff ..).mp got
      refine kick_ok ?_ ?_ _
      · exact wide
      · simp only [Node.out,Node.stored,State.stored,Bank.add,LZ.Tape.out_size,len,room];omega

theorem outer {sent : Bytes} {s : Resume.Stage} (rel : Rel sent u s)
    (start : Fits q (.outer u)) (k : Nat) (bs : Bits) :
    Safe q (engage k q u bs) := by
  cases rel with
  | @payload _ e b f h kind valid =>
    cases kind with
    | raw => exact rawSafe start.1 start.2 _ _ _
    | _ => exact other (k := k) (bs := bs) (by trivial) start (by trivial)
  | @body _ _ _ _ _ _ _ m valid =>
    cases m with
    | zero => exact other (k := k) (bs := bs) (by trivial) start (by trivial)
    | succ => exact positive start.1 start.2 valid _ _ _ _ _
  | _ => exact other (k := k) (bs := bs) (by trivial) start (by trivial)

theorem each {sent : Bytes} {u : Node} {v : View} (rel : Sim k sent u v)
    (enough : Fits q u) (bs : Bits) :
    Safe q (step k q u bs) := by
  cases rel with
  | outer ok => exact outer ok enough _ _
  | inner ok =>
    rw [step];split
    · exact ref enough.1 enough.2 ok _
    · exact letter enough.1 enough.2 _

theorem run {u : Node} (live : Ready k u) (fits : Fits q u) (bs : Bits) :
    Safe q (drive k q u bs live) := by
  have paid : Safe q (step k q u bs) := by
    obtain ⟨_,_,rel⟩ := live;exact each rel fits _
  rw [drive];split
  next z r hit =>
    rw [hit] at paid
    exact run (live.continueTo hit).1 paid r
  all_goals
    rename_i hit
    rw [hit] at paid;exact paid
termination_by score k u bs
decreasing_by apply (live.continueTo (q := q) _).2;assumption

end RCompress.Brotli.Micro.Space
