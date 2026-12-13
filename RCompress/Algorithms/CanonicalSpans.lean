import RCompress.Algorithms.StopRows

namespace RCompress.LZ.Span

def clamp (cap : Nat) (x : Span) : Option Span :=
  if x.lo ≤ cap then some (x.clip cap) else none

def restrict (cap : Nat) (xs : List Span) := xs.filterMap (clamp cap)

def Has (xs : List Span) (d n : Nat) := ∃ s ∈ xs, s.contains d n

def Canonical (lo : Nat) (xs : List Span) :=
  sorted xs ∧ ∀ s ∈ xs, s.lo = lo ∧ s.lo ≤ s.hi

variable {s t : Span} {xs ys : List Span} {lo d n cap : Nat}

theorem clamped (h : clamp cap s = some t) : s.lo ≤ cap ∧ t = s.clip cap := by
  rw [clamp] at h
  split at h
  next yes => exact ⟨yes,(Option.some.inj h).symm⟩
  next => contradiction

theorem has_iff : Has (restrict cap xs) d n ↔ Has xs d n ∧ n ≤ cap := by
  constructor
  · rintro ⟨s,hit,same,low,high⟩
    obtain ⟨t,mem,ok⟩ := List.mem_filterMap.mp hit
    obtain ⟨_,rfl⟩ := clamped ok
    exact ⟨⟨t,mem,same,low,(Nat.le_min.mp high).1⟩,(Nat.le_min.mp high).2⟩
  · rintro ⟨⟨s,hit,same,low,high⟩,le⟩
    exact ⟨s.clip cap,List.mem_filterMap.mpr
      ⟨s,hit,by rw [clamp,ite_eq_left (Nat.le_trans low le)]⟩,same,low,Nat.le_min.mpr ⟨high,le⟩⟩

theorem lifted (c : Canonical lo xs) (cap : Nat) : Canonical lo (restrict cap xs) := by
  constructor
  · apply List.Pairwise.filterMap _ _ c.1
    intro x y h a ha b hb
    rw [(clamped ha).2,(clamped hb).2]
    exact h
  · intro s mem
    obtain ⟨t,hit,ok⟩ := List.mem_filterMap.mp mem
    obtain ⟨le,rfl⟩ := clamped ok
    exact ⟨(c.2 _ hit).1,Nat.le_min.mpr ⟨(c.2 _ hit).2,le⟩⟩

theorem injective (order : sorted xs) (x : s ∈ xs) (y : t ∈ xs)
    (eq : s.distance = t.distance) : s = t := by
  induction xs with
  | nil => contradiction
  | cons u us ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp x with rfl|later
    · rcases List.mem_cons.mp y with rfl|rest
      · rfl
      · have := head _ rest;omega
    rcases List.mem_cons.mp y with rfl|rest
    · have := head _ later;omega
    · exact ih tail later rest

theorem subset (ax : Canonical lo xs) (ay : Canonical lo ys)
    (same : ∀ d n, Has xs d n ↔ Has ys d n) : xs ⊆ ys := by
  intro s hit
  have last : Has xs s.distance s.hi := ⟨s,hit,rfl,(ax.2 _ hit).2,Nat.le_refl _⟩
  obtain ⟨t,mem,d,_,hi⟩ := (same ..).mp last
  have endT : Has ys t.distance t.hi := ⟨t,mem,rfl,(ay.2 _ mem).2,Nat.le_refl _⟩
  obtain ⟨u,where_,e,_,le⟩ := (same ..).mpr endT
  have h := injective ax.1 where_ hit (e.trans d)
  subst u
  have loEq := (ax.2 _ hit).1.trans (ay.2 _ mem).1.symm
  have eq : s = t := by cases s;cases t;simp only at d loEq hi le;congr <;> omega
  rwa [eq]

theorem list_eq (ax : Canonical lo xs) (ay : Canonical lo ys)
    (same : ∀ d n, Has xs d n ↔ Has ys d n) : xs = ys := by
  have nx : xs.Nodup := ax.1.imp (fun {a b} h eq => by subst b;omega)
  have ny : ys.Nodup := ay.1.imp (fun {a b} h eq => by subst b;omega)
  have perm := (List.perm_ext_iff_of_nodup nx ny).mpr (fun _ =>
    ⟨fun m => subset ax ay same m,fun m => subset ay ax (fun _ _ => (same ..).symm) m⟩)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => by omega) ax.1 ay.1 perm

end RCompress.LZ.Span
