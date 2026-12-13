import RCompress.Cost.Ahead

namespace RCompress.Wire.Machine.Refill.Problem

variable {σ α : Type} {p : Problem σ α} {i j n q : Nat}

instance decActive (p : Problem σ α) (i : Nat) : Decidable (p.active i) := by
  unfold active;infer_instance

def choices (p : Problem σ α) (i : Nat) :=
  ((List.range' 1 8).filter fun w =>
    decide (i+w ≤ p.input.length ∧ w ≤ max 1 p.limit ∧ p.retained i + 8*w ≤ 64)).map (i+·)

theorem choice (live : p.active i) : j ∈ p.choices i ↔ p.Legal i j := by
  simp only [choices,List.mem_map,List.mem_filter,List.mem_range',Nat.one_mul,decide_eq_true_eq]
  constructor
  · rintro ⟨w,⟨⟨x,l,rfl⟩,h,b,fit⟩,rfl⟩
    exact ⟨live,by omega,h,by omega,by omega⟩
  · intro legal
    have := legal.space
    have := legal.advances
    have := legal.within
    exact ⟨j-i,⟨⟨j-i-1,by omega,by omega⟩,by omega,legal.cap,legal.space⟩,by omega⟩

inductive Finish (p : Problem σ α) : Nat → Nat → Prop where
  | stop {i : Nat} : ¬p.active i → Finish p i 0
  | step {i j n : Nat} : Legal p i j → Finish p j n → Finish p i (n+1)

/-- Exhaustively enumerate call counts, retaining multiplicity of
    different policies. Only for small inputs. -/
def enumerate (p : Problem σ α) (i : Nat) : Nat → List Nat
  | 0 => if p.active i then [] else [0]
  | fuel+1 =>
    if p.active i then (p.choices i).flatMap (fun j => (enumerate p j fuel).map Nat.succ)
    else [0]

theorem finish_iff {fuel : Nat} :
    n ∈ p.enumerate i fuel ↔ p.Finish i n ∧ n ≤ fuel := by
  induction fuel generalizing i n with
  | zero =>
    rw [enumerate]
    constructor
    · split
      · simp
      next ended => rintro hit;have := List.mem_singleton.mp hit;subst n;exact ⟨.stop ended,by omega⟩
    · rintro ⟨ok,le⟩
      cases ok with
      | stop ended => simp [ended]
      | step => omega
  | succ fuel ih =>
    rw [enumerate]
    constructor
    · split
      next live =>
        intro hit
        obtain ⟨j,inList,r⟩ := List.mem_flatMap.mp hit
        obtain ⟨k,valid,rfl⟩ := List.mem_map.mp r
        obtain ⟨ok,le⟩ := ih.mp valid
        exact ⟨.step ((choice live).mp inList) ok,by omega⟩
      next ended => rintro hit;have := List.mem_singleton.mp hit;subst n;exact ⟨.stop ended,by omega⟩
    · rintro ⟨ok,le⟩
      cases ok with
      | stop ended => simp [ended]
      | step h tail =>
        rw [ite_eq_left h.open_]
        exact List.mem_flatMap.mpr ⟨_,(choice h.open_).mpr h,List.mem_map.mpr
          ⟨_,ih.mpr ⟨tail,by omega⟩,rfl⟩⟩

theorem Finish.path (done : p.Finish i n) (start : p.Path q i) :
    ∃ j, p.Path (q+n) j ∧ ¬p.active j := by
  induction done generalizing q with
  | stop ended => exact ⟨_,start,ended⟩
  | @step i j n legal _ ih =>
    rw [show q+(n+1) = q+1+n by omega]
    exact ih (.more start legal)

theorem Path.finish (path : p.Path q i) (endAt : p.Finish i n) : p.Finish 0 (q+n) := by
  induction path generalizing n with
  | origin => rwa [Nat.zero_add]
  | @more q i j prev step ih =>
    rw [show q+1+n = q+(n+1) by omega];exact ih (.step step endAt)

theorem oracle (p : Problem σ α) (safe : p.reader.Fits) (ok : p.reader.Ready p.start) :
    let counts := p.enumerate 0 p.input.length
    p.count ∈ counts ∧ ∀ n ∈ counts, p.count ≤ n := by
  have greed := optimal p safe ok
  refine ⟨finish_iff.mpr ⟨greed.path.finish (.stop greed.arrived),
    Nat.le_trans greed.path.no_skip.1 greed.path.inside⟩,?_⟩
  intro n mem
  obtain ⟨_,path,done⟩ := (finish_iff.mp mem).1.path .origin
  rw [Nat.zero_add] at path
  exact greed.le path done

end RCompress.Wire.Machine.Refill.Problem
