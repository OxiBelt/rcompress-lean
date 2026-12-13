import RCompress.Algorithms.CutGrid
import RCompress.Formats.Deflate.Assembly

namespace RCompress.Deflate.Split
open LZ

structure Factory where
  options : Bytes → Bytes → List Piece
  nonempty : ∀ h xs, options h xs ≠ []
  ok : ∀ h xs p, p ∈ options h xs → Valid h xs p
  cap : Nat
  bound : ∀ h xs, (options h xs).length ≤ cap

def recipes (f : Factory) (a : Cut.Grid) (i j : Nat) :=
  f.options (a.previous 32768 i) (a.part i j)

def incoming (f : Factory) (a : Cut.Grid) (s : Cut.Schedule) (j : Nat) :=
  (s.prev j).flatMap fun i => (recipes f a i j).map fun p => Cut.Edge.mk i p

variable {f : Factory} {a : Cut.Grid} {s : Cut.Schedule} {i j : Nat} {e : Cut.Edge Piece}

theorem edge_iff : e ∈ incoming f a s j ↔
    e.src ∈ s.prev j ∧ e.piece ∈ recipes f a e.src j := by
  cases e
  simp [incoming]

theorem count (f : Factory) (a : Cut.Grid) (s : Cut.Schedule) (j : Nat) :
    (incoming f a s j).length ≤ s.bound*f.cap := by
  have small (xs : List Nat) :
      (xs.flatMap fun i => (recipes f a i j).map (Cut.Edge.mk i)).length ≤ xs.length*f.cap := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
      have := f.bound (a.previous 32768 x) (a.part x j)
      unfold recipes at *
      omega
  exact Nat.le_trans (small _) (Nat.mul_le_mul_right _ (s.limit _))

def chart (f : Factory) (a : Cut.Grid) (s : Cut.Schedule) : Cut.Graph Piece where
  incoming := incoming f a s
  advance := advance
  earlier j _ h := s.earlier (j+1) _ (edge_iff.mp h).1
  total j := by
    have live : recipes f a j (j+1) ≠ [] := f.nonempty _ _
    obtain ⟨p,hit⟩ := List.exists_mem_of_ne_nil _ live
    exact List.ne_nil_of_mem (edge_iff (e := ⟨j,p⟩) |>.mpr ⟨s.neighbor j,hit⟩)
  mono := monotone

theorem transfer {h h' xs : Bytes} {p : Piece}
    (sound : ∀ ts, Expands limits h ts xs → Expands limits h' ts xs) (ok : Valid h xs p) :
    Valid h' xs p := by
  cases p <;> simp only [Valid] at ok ⊢
  · assumption
  · exact sound _ ok
  · exact ⟨sound _ ok.1,ok.2⟩

theorem recover {h xs : Bytes} {p : Piece} (ok : Valid (retain 32768 h) xs p) :
    Valid h xs p := transfer (fun _ => (expands_trim (p := limits) (h := h)).mp) ok

theorem sound (f : Factory) (s : Cut.Schedule) (width : Nat) (h xs : Bytes) :
    Sound (chart f (Cut.grid width h xs) s) h (Cut.before width xs) := by
  refine ⟨by simp [Cut.before],rfl,?_⟩
  intro j e mem
  obtain ⟨src,ok⟩ := edge_iff.mp mem
  have legal := f.ok _ _ _ ok
  rw [Cut.history] at legal
  exact ⟨_,Cut.partition _ _ _ (Nat.le_of_lt (s.earlier _ _ src)),recover legal⟩

def graph (f : Factory) (a : Cut.Grid) (span : Nat) :=
  chart f a (Cut.schedule span a.stop)

def plan (f : Factory) (a : Cut.Grid) (span : Nat) :=
  Cut.solve (graph f a span) a.stop

def encode (f : Factory) (width span : Nat) (h xs : Bytes) :=
  wire (plan f (Cut.grid width h xs) span)

theorem encoded (f : Factory) (width span : Nat) (h xs : Bytes) :
    Stream .complete 32768 h xs (encode f width span h xs) ∧
    (encode f width span h xs).length = ((plan f (Cut.grid width h xs) span).cost+7)/8 := by
  let a := Cut.grid width h xs
  have valid := sound f (Cut.schedule span a.stop) width h xs
  have result := path_wire valid (Cut.solved _ a.stop).path (Nat.succ_pos _)
  rw [Cut.last] at result
  exact result

theorem direct (f : Factory) (width span : Nat) (h xs : Bytes) {p : Piece}
    (live : p ∈ f.options (retain 32768 h) xs) :
    (plan f (Cut.grid width h xs) span).cost ≤ advance p 0 := by
  let a := Cut.grid width h xs
  have mem : p ∈ recipes f a 0 a.stop := by
    have out : a.part 0 a.stop = xs := by
      have h := Cut.partition width h xs (Nat.zero_le a.stop)
      rw [Cut.last] at h
      simpa [Cut.before,a,Cut.grid,Cut.Grid.part] using h
    rw [recipes,out]
    have pre : a.previous 32768 0 = retain 32768 h := by
      unfold a
      rw [Cut.history]
      simp [Cut.before]
    rw [pre];exact live
  let e : Cut.Edge Piece := ⟨0,p⟩
  have edge : e ∈ (graph f a span).incoming a.stop :=
    (edge_iff (e := e) (s := Cut.schedule span a.stop) (a := a) (j := a.stop)).mpr
      ⟨Cut.direct span a.stop (Nat.succ_pos _),mem⟩
  exact (Cut.solved (graph f a span) a.stop).least _ (.edge (e := e) edge .origin)

end RCompress.Deflate.Split
