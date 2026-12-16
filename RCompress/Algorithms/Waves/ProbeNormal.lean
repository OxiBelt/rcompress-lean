import RCompress.Algorithms.Waves.ProbeInclusion

namespace RCompress.LZ.Wave.Joint.Probe.Normal
variable {n : Nat}

inductive Form (n : Nat) where
  | header
  | fees (order : List (Key n))
  deriving BEq, Repr, DecidableEq

def Form.Valid : Form n → Prop
  | .header => True
  | .fees qs => qs.Perm (edges n)

def Form.tree : Form n → Tree n
  | .header => Tree.inspect n
  | .fees qs => Tree.scan qs

def form (t : Tree n) : Form n :=
  let order := t.path (blank n)
  if none ∈ order then .header else .fees order

theorem valid {t : Tree n} (mem : t ∈ Oracle.library n) : (form t).Valid := by
  simp only [form]
  split
  · trivial
  next no =>
    have all := missing ((Oracle.correct mem).cert (blank n)) (fun off => no off.1)
    have unique := (Oracle.bounded mem (blank n)).1
    have nd : (edges n).Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun ne eq => ne (Option.some.inj eq)) (List.nodup_finRange _)
    apply (List.perm_ext_iff_of_nodup unique nd).mpr
    intro j
    cases j with
    | none => exact iff_of_false no (Probe.header n)
    | some i => exact iff_of_true (all i) (edge_mem i)

theorem Form.exact {z : Form n} (ok : z.Valid) : z.tree.Exact := by
  cases z with
  | header => exact Tree.inspect_exact n
  | fees qs =>
    change qs.Perm (edges n) at ok
    exact Tree.scan_ok (fun i => ok.mem_iff.mpr (edge_mem i))

theorem reduces {t : Tree n} (ok : t.Exact) (x : Input n) :
    (form t).tree.path x ⊆ t.path x := by
  simp only [form]
  split
  next hit => exact Tree.inspect_subset ok hit x
  next no => exact Tree.scan_subset ok no x

theorem normal {t : Tree n} (ok : t.Exact) :
    ∃ f : Form n, f.Valid ∧ ∀ x, f.tree.path x ⊆ t.path x := by
  obtain ⟨u,mem,below⟩ := Oracle.complete ok
  exact ⟨form u,valid mem,fun x _ hit => below x (reduces (Oracle.correct mem) x hit)⟩

end RCompress.LZ.Wave.Joint.Probe.Normal
