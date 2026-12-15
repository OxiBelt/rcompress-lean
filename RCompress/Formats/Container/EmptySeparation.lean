import RCompress.Formats.Container.DirectorySeparation
import RCompress.Formats.Container.PacketExecution

namespace RCompress.Container.Gaps
open Builder Placement

def Simple (v : Piece) :=
  v = .padding 0 ∨ v = Store.piece [] ∨ (∃ d, v = .directory d) ∨ ∃ f, v = .footer f

def Clean (m : Machine) := m.live = none ∧ m.collected.active = none ∧ m.collected.notes = []

def present (v : Piece) := decide (v = Store.piece [])

theorem progress (p : Policy) (s : Brotli.Standard) (m : Machine) (done : Clean m)
    (offset : Nat) (v : Piece) (ok : Simple v) :
    ∃ t, Transition p s m 0 offset v t 0 ∧ Clean t ∧
       t.exported.visible = m.exported.visible ++ List.replicate (present v).toNat ([] : Bytes) := by
  have stopped : Stopped m.live := by rw [done.1];trivial
  have halt : m.halt = m := by rw [Machine.halt,← done.1]
  rcases ok with rfl | rfl | ⟨d,rfl⟩ | ⟨f,rfl⟩
  · exact ⟨m,.pad,done,by change _ = _ ++ [];simp⟩
  · let c : Content := ⟨offset,Store.header,[]⟩
    let t := m.collected.complete c (c.whole ⟨false,none⟩)
    have step : Transition p s m 0 offset (Store.piece []) ⟨t,none⟩ 0 :=
      .item (h := Store.header) (xs := []) (k := 0) (raw := Store.header.put) (.raw stopped (Nat.le_refl _))
        (.whole rfl done.2.1 trivial)
    refine ⟨_,step,⟨rfl,rfl,done.2.2⟩,?_⟩
    simp [Machine.exported,Archive.visible,t,Collection.complete,Collection.remember,c,
      Content.whole,present,List.filter_append]
  · exact ⟨_,.directory stopped,by rwa [halt],by rw [halt];change _ = _ ++ [];simp⟩
  · exact ⟨_,.footer stopped,by rwa [halt],by rw [halt];change _ = _ ++ [];simp⟩

end RCompress.Container.Gaps

namespace RCompress.Container.Gaps
open Builder Placement

theorem visible (p : Policy) (s : Brotli.Standard) (m : Machine) (done : Clean m)
    (offset : Nat) (ps : List Piece) (ok : ∀ v ∈ ps, Simple v) :
    ∃ t, Run p s m 0 (locate offset (core ps)) t 0 ∧ Clean t ∧
      t.exported.visible = m.exported.visible ++ List.replicate (ps.countP present) ([] : Bytes) := by
  induction ps generalizing offset m with
  | nil => exact ⟨m,.nil,done,by simp⟩
  | cons v vs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨u,one,h,eq⟩ := progress p s m done offset v first
    obtain ⟨t,run,clean,tail⟩ := ih u h (offset+(Chunk.make v).size) rest
    rw [core,List.map_cons,locate]
    refine ⟨t,.cons one run,clean,?_⟩
    rw [tail,eq,List.countP_cons,List.append_assoc]
    cases present v <;> simp [List.replicate_succ]

theorem payload {k : Nat} (xs : List (Fin k)) :
    (∀ v ∈ pieces xs, Simple v) ∧ (pieces xs).countP present = xs.length := by
  induction xs with
  | nil => exact ⟨by simp [pieces],rfl⟩
  | cons i is ih =>
    have allowed (n : Nat) : ∀ v ∈ pad n, Simple v :=
      fun _ h => .inl (List.eq_of_mem_replicate h)
    have count (n : Nat) : (pad n).countP present = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [show pad (n+1) = Piece.padding 0 :: pad n from List.replicate_succ,
          List.countP_cons,ih];rfl
    rw [pieces,List.flatMap_cons,cell]
    change (∀ v ∈ (pad _ ++ Store.piece [] :: pad _) ++ pieces is, Simple v) ∧
      ((pad _ ++ Store.piece [] :: pad _) ++ pieces is).countP present = _
    rw [List.forall_mem_append,List.forall_mem_append,List.forall_mem_cons,
      List.countP_append,List.countP_append,List.countP_cons,count,count,ih.2]
    exact ⟨⟨⟨allowed _,Or.inr (.inl rfl),allowed _⟩,ih.1⟩,by simp [present,Nat.add_comm]⟩

end RCompress.Container.Gaps

namespace RCompress.Container.Gaps
open Builder Placement

variable {k : Nat} {xs ys : List (Fin k)}

theorem complete (p : Policy) (s : Brotli.Standard) (ok : Room k xs.length) :
    unpack p s 0 (data p.profile.convention xs ++ appendix xs) =
      some (List.replicate xs.length ([] : Bytes)) := by
  let d := dir (pieces xs)
  let chunks := (split xs).complete d
  have simple : ∀ v ∈ chunks, Simple v := by
    simp only [chunks,Split.complete,Split.insert,split,List.forall_mem_append,
      List.forall_mem_singleton]
    exact ⟨⟨⟨(payload xs).1,.inr (.inr (.inl ⟨_,rfl⟩))⟩,by simp⟩,.inr (.inr (.inr ⟨_,rfl⟩))⟩
  have len : chunks.countP present = xs.length := by
    simp only [chunks,Split.complete,Split.insert,split,List.countP_append,(payload xs).2,
      List.countP_nil,List.countP_cons]
    rfl
  have start : Clean {} := ⟨rfl,rfl,rfl⟩
  obtain ⟨t,run,h,eq⟩ := visible p s {} start 5 chunks simple
  rw [len] at eq
  have done : t.Final := by
    refine ⟨by rw [h.1];trivial,h.2.1,?_⟩
    unfold Repeats.Consistent
    rw [h.2.2]
    exact .inl rfl
  have rows : ((split xs).file p.profile d).entries = locate 5 (core chunks) := by
    rw [Frame.entries,offsets_eq];rfl
  exact unpack_iff.mpr ⟨_,⟨_,t,0,inspect_iff.mp (correct p.profile ok),
    by rw [rows];exact run,done,rfl⟩,eq⟩

theorem decision (p : Policy) (s : Brotli.Standard) (ok : Room k xs.length)
    (same : xs.length = ys.length) :
    unpack p s 0 (data p.profile.convention xs ++ appendix ys) =
      if xs = ys then some (List.replicate xs.length ([] : Bytes)) else none := by
  split
  next eq => subst ys;exact complete p s ok
  next diff => simp [unpack,extract,mismatch p.profile ok same diff]

end RCompress.Container.Gaps
