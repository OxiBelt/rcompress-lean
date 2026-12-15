import RCompress.Algorithms.Waves.GraphHorizon

namespace RCompress.LZ.Wave.Joint.HistoryGraph
open HashIndex

def limited (p : Limits) (budget : Nat) : Limits := {p with window := min p.window budget}

def clip (p : Limits) (a : Buffer) (slots depth budget : Nat) :=
  Graph.indexed (limited p budget) a slots (min depth (min p.window budget))

variable {p : Limits} {a : Buffer} {i slots depth budget : Nat} {ts : List Token} {t : Token}

theorem edge :
    Edge (limited p budget) a i t ↔ Edge p a i t ∧ fits budget t := by
  cases t with
  | lit => simp [literal,fits]
  | copy d n =>
    simp only [edge_interval,limited,LZ.minimum,matchLength,LZ.cap,fits,decide_eq_true_eq]
    omega

theorem allowed :
    (clip p a slots depth budget).Allowed i t ↔
      (Graph.indexed p a slots depth).Allowed i t ∧ fits budget t := by
  cases t with
  | lit b =>
    simp [clip,Graph.Allowed,Graph.indexed,literal,fits]
  | copy d n =>
    simp only [clip,Graph.Allowed,Graph.indexed,Graph.visits,edge]
    constructor
    · rintro ⟨⟨valid,fit⟩,mem⟩
      rw [← List.take_take] at mem
      have : i-d ∈ (row (HashIndex.build slots a) i).take depth := by
        rw [List.take_take,Nat.min_comm,← List.take_take] at mem
        exact List.mem_of_mem_take mem
      exact ⟨⟨valid,this⟩,fit⟩
    · rintro ⟨⟨valid,hit⟩,fit⟩
      have size := valid.move
      have live : i < a.size := by omega
      have win := (edge_copy.mp valid).1.1
      change decide (d ≤ budget) = true at fit
      have low := of_decide_eq_true fit
      refine ⟨⟨valid,fit⟩,?_⟩
      rw [Nat.min_comm,← List.take_take]
      exact Graph.near (row := (row (HashIndex.build slots a) i).take depth) (row_order slots a i).take (fun j yes => (row_iff live).mp (List.mem_of_mem_take yes) |>.1)
        hit (by omega)

theorem route :
    (clip p a slots depth budget).Route i ts ↔
      (Graph.indexed p a slots depth).Route i ts ∧ Rebase.required ts ≤ budget := by
  induction ts generalizing i with
  | nil => simp [Graph.Route,clip,Graph.indexed,Rebase.required]
  | cons t ts ih =>
    rw [Graph.Route,Graph.Route,allowed,ih,split_history]
    exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩,fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩⟩

end RCompress.LZ.Wave.Joint.HistoryGraph

namespace RCompress.LZ.Wave.Joint.HistoryGraph

variable {p : Limits} {a : Buffer} {i slots depth budget : Nat} {ts : List Token}

theorem cover (long : 3 ≤ p.minLength) (deep : min p.window budget ≤ depth) :
    (clip p a slots depth budget).Route i ts ↔ Parse (limited p budget) a i ts :=
  Graph.complete_iff long (Nat.le_min.mpr ⟨deep,Nat.le_refl _⟩)

theorem horizon (p : Limits) (a : Buffer) (slots depth budget i : Nat) :
    Ring.horizon (clip p a slots depth budget) i ≤
      Ring.horizon (Graph.indexed p a slots depth) i := by
  apply Ring.sharp.mpr
  intro j lo t hit
  have member := (allowed.mp (Graph.edges_iff.mp hit)).1
  have bound := Ring.sharp.mp
    (Nat.le_refl (Ring.horizon (Graph.indexed p a slots depth) i))
  exact bound j lo t (Graph.edges_iff.mpr member)

variable {σ τ : Type} {g : Tariff σ τ} {w : Nat} {x : Price}

theorem charges :
    Attained g ((clip p a slots depth budget).Route i) w budget x ↔
      Attained g ((Graph.indexed p a slots depth).Route i) w budget x := by
  constructor
  · rintro ⟨ts,hit,pay,witness⟩
    exact ⟨_,(route.mp hit).1,pay,witness⟩
  · rintro ⟨ts,hit,pay,ops,prog,task⟩
    exact ⟨_,route.mpr ⟨hit,prog.required_le⟩,pay,ops,prog,task⟩

theorem equivalent [DecidableEq σ] (wide : 0 < w) :
    x ∈ (search g (clip p a slots depth budget) w budget i).map Solution.price ↔
    x ∈ (search g (Graph.indexed p a slots depth) w budget i).map Solution.price := by
  simp only [optimal wide,Efficient,charges]

theorem total (long : 3 ≤ p.minLength) (deep : min p.window budget ≤ depth) :
    (clip p a slots depth budget).Route i ts ↔ Parse p a i ts ∧ Rebase.required ts ≤ budget := by
  rw [cover long deep]
  induction ts generalizing i with
  | nil => simp [parse_nil,Rebase.required]
  | cons t ts ih =>
    rw [parse_cons,parse_cons,edge,ih,split_history]
    exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩,fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩⟩

end RCompress.LZ.Wave.Joint.HistoryGraph
