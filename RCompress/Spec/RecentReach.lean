import RCompress.Algorithms.RecentSlots
import RCompress.Algorithms.DirectPackets

namespace RCompress.Brotli.Encode.Cache

def destinations (r : Recent) : Phrase → List Recent
  | .tail _ => [r]
  | .back _ d _ =>
    let next := Recent.mk d r.last r.second r.third
    if d = r.last then [r,next] else [next]

def endings (r : Recent) : List Phrase → List Recent
  | [] => [r]
  | q::ps => (destinations r q).flatMap (fun t => endings t ps)

variable {mode : Config} {r t : Recent} {w : Nat}
  {q : Phrase} {packet : Packet} {ps : List Phrase} {qs : List Packet}

theorem holds (ok : Spells mode.params r q packet t) : t ∈ destinations r q := by
  cases ok with
  | tail => exact List.mem_cons_self ..
  | @back xs d n hide i cmd valid reuse =>
    rw [destinations,Recent.record]
    by_cases special : i.code = 0
    · have eq := (Index.short valid (by omega)).2.2
      rw [special] at eq
      have last : r.last = d := eq
      rw [ite_eq_left last.symm,ite_eq_left special]
      exact List.mem_cons_self ..
    · rw [ite_eq_right special]
      split <;> simp

theorem realized (width : legal w) (ok : Feasible w q) (mode : Config) (seen : t ∈ destinations r q) :
    ∃ packet, Spells mode.params r q packet t := by
  cases q with
  | tail xs =>
    have eq : t = r := List.mem_singleton.mp seen
    subst t
    exact ⟨_,.tail (Write.fill_valid ok.2)⟩
  | back xs d n =>
    obtain ⟨lo,high,small,cap⟩ := ok
    have valid : Command.Valid ⟨xs.length,n,false⟩ := by simp [Command.Valid];omega
    have enough := Nat.le_trans (Nat.le_trans high (size_bound width)) (room mode)
    obtain ⟨numericChoice,tag⟩ := numeric_ok (p := mode.params) rfl lo enough r
    have moved : ∃ y, Spells mode.params r (.back xs d n) y ⟨d,r.last,r.second,r.third⟩ := by
      have route := Spells.back valid numericChoice (fun e => by contradiction)
      rw [Recent.record,ite_eq_right (by omega)] at route
      exact ⟨_,route⟩
    rw [destinations] at seen
    split at seen
    next same =>
      rcases List.mem_cons.mp seen with eq|next
      · subst t
        have pick : Index.Valid ⟨0,0⟩ mode.params r d := by
          exact ⟨⟨Nat.lt_of_lt_of_le (by decide : 0 < 64) (extent mode).1,.inl rfl⟩,
            Nat.two_pow_pos _,same.symm,lo⟩
        exact ⟨_,.back valid pick (by simp)⟩
      · rw [List.mem_singleton.mp next];exact moved
    next => rw [List.mem_singleton.mp seen];exact moved

theorem reachable (width : legal w) (ok : ∀ q ∈ ps, Feasible w q) :
    t ∈ endings r ps ↔ ∃ qs, Schedule mode.params r ps qs t := by
  induction ps generalizing r with
  | nil =>
    constructor
    · intro hit;rw [List.mem_singleton.mp hit];exact ⟨_,.nil _⟩
    · rintro ⟨_,s⟩;cases s;exact List.mem_cons_self ..
  | cons q ps ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    rw [endings,List.mem_flatMap]
    constructor
    · rintro ⟨a,head,tail⟩
      obtain ⟨packet,given⟩ := realized width first mode head
      obtain ⟨qs,more⟩ := (ih rest).mp tail
      exact ⟨_,.cons given more⟩
    · rintro ⟨_,s⟩
      cases s with
      | cons one more => exact ⟨_,holds one,(ih rest).mpr ⟨_,more⟩⟩

end RCompress.Brotli.Encode.Cache
