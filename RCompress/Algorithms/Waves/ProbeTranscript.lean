import RCompress.Algorithms.Waves.ProbeRegret

namespace RCompress.LZ.Wave.Joint.Probe

/-- A deterministic, finite decision tree. Only a leaf contains the output. -/
inductive Tree (n : Nat) where
  | done (out : Fin n → Bool)
  | ask (key : Key n) (branch : Bool → Tree n)

namespace Tree
variable {n : Nat}

def path : Tree n → Input n → List (Key n)
  | .done _,_ => []
  | .ask key f,x => key :: (f (x key)).path x

def run : Tree n → Input n → Fin n → Bool
  | .done out,_ => out
  | .ask key f,x => (f (x key)).run x

def Exact (t : Tree n) := ∀ x, t.run x = output x

variable {x y : Input n} {t : Tree n}

theorem transcript (agree : Agrees (t.path x) x y) :
    t.path y = t.path x ∧ t.run y = t.run x := by
  induction t with
  | done => exact ⟨rfl,rfl⟩
  | ask j f ih =>
    rw [path] at agree
    have same := agree _ List.mem_cons_self
    have ⟨a,b⟩ := ih (x j) (fun k seen => agree _ (List.mem_cons_of_mem _ seen))
    rw [path,path,run,run,← same,a,b]
    exact ⟨rfl,rfl⟩

theorem Exact.cert (ok : t.Exact) (x : Input n) : Certificate x (t.path x) := by
  intro y agree
  rw [← ok x,← ok y]
  exact (transcript agree).2.symm

theorem before {pre post : List (Key n)} {j : Key n}
    (eq : t.path x = pre ++ j::post) (agree : Agrees pre x y) :
    ∃ more, t.path y = pre ++ j::more := by
  induction t generalizing pre with
  | done =>
    have len := congrArg List.length eq
    simp [path] at len
  | ask k f ih =>
    cases pre with
    | nil =>
      rw [path,List.nil_append,List.cons.injEq] at eq
      exact ⟨_,by rw [path,← eq.1];rfl⟩
    | cons p pre =>
      rw [path,List.cons_append,List.cons.injEq] at eq
      obtain ⟨rfl,orig⟩ := eq
      have same := agree _ List.mem_cons_self
      obtain ⟨rest,yes⟩ := ih (x k) orig (fun i m => agree _ (List.mem_cons_of_mem _ m))
      exact ⟨rest,by rw [path,← same,yes,List.cons_append]⟩

def capture (qs : List (Key n)) (x : Input n) : Input n :=
  fun j => if j ∈ qs then x j else false

def collect : List (Key n) → (Input n → Tree n) → Tree n
  | [],k => k (fun _ => false)
  | j::js,k => .ask j fun v =>
      collect js (fun a => k (fun i => if i = j then v else a i))

theorem read (qs : List (Key n)) (k : Input n → Tree n) (x : Input n) :
    (collect qs k).path x = qs ++ (k (capture qs x)).path x ∧
    (collect qs k).run x = (k (capture qs x)).run x := by
  induction qs generalizing k with
  | nil =>
    have base : capture [] x = fun _ => false := by funext i;simp [capture]
    rw [base]
    exact ⟨rfl,rfl⟩
  | cons j js ih =>
    have eq : (fun i => if i = j then x j else capture js x i) = capture (j::js) x := by
      funext i
      by_cases h : i = j <;> simp [capture,h]
    rw [collect,path,run,List.cons_append]
    have ⟨a,b⟩ := ih (fun f => k (fun i => if i = j then x j else f i))
    rw [a,b,eq];exact ⟨rfl,rfl⟩

end Tree
end RCompress.LZ.Wave.Joint.Probe
