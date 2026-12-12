import RCompress.Formats.Shared.Affixes

namespace RCompress.Shared
open Wire ByteGrammar Brotli

structure Recipe where
  pre : UInt8
  post : UInt8
  id : UInt8
  deriving BEq, Repr, DecidableEq

namespace Recipe

def parser : ByteGrammar Recipe := do
  let a ← byte
  let b ← byte
  let c ← byte
  return ⟨a,b,c⟩

def put (r : Recipe) := [r.pre,r.post,r.id]

theorem canonical : Canonical parser (fun _ => True) put := by
  intro r bs
  constructor
  · rintro ⟨a,_,_,rfl,⟨b,_,_,rfl,sub,rfl⟩,rfl⟩
    obtain ⟨c,rfl,rfl⟩ := bind_pure.mp sub
    exact ⟨trivial,rfl⟩
  · rintro ⟨_,rfl⟩
    exact ⟨r.pre,_,_,rfl,⟨r.post,_,_,rfl,bind_pure.mpr ⟨r.id,rfl,rfl⟩,rfl⟩,rfl⟩

def shifts (r : Recipe) := r.id == 21 || r.id == 22

def legal (r : Recipe) (count param : Nat) :=
  r.pre.toNat < count ∧ r.post.toNat < count ∧ r.id.toNat ≤ 22 ∧
    (r.id.toNat ≤ 20 → param = 0)

instance (r : Recipe) (c p : Nat) : Decidable (r.legal c p) := by unfold legal;infer_instance

theorem op_exists {id p : Nat} (cap : id ≤ 22) (zero : id ≤ 20 → p = 0) :
    ∃ a, sharedAction id p = some a := by
  unfold sharedAction
  repeat' first | exact ⟨_,rfl⟩ | contradiction | omega | split

end Recipe

structure Recipes where
  strings : List Bytes
  ops : List Recipe
  params : List Nat
  deriving BEq, Repr, DecidableEq

namespace Recipes

def required (rs : List Recipe) := if rs.any Recipe.shifts then rs.length else 0

def parameter (g : Recipes) (i : Nat) := g.params[i]?.getD 0

def entries (g : Recipes) := g.strings ++ [[]]

def refs (g : Recipes) := ∀ v ∈ g.ops.zipIdx, v.1.legal g.entries.length (g.parameter v.2)

instance (g : Recipes) : Decidable g.refs := by unfold refs;infer_instance

def Valid (g : Recipes) :=
  Affixes.Valid g.strings ∧ g.ops.length < 256 ∧
  g.params.length = required g.ops ∧ (∀ p ∈ g.params, p < 65536) ∧ g.refs

def put (g : Recipes) :=
  Affixes.put g.strings ++ (putList Recipe.put g.ops ++ g.params.flatMap (little 2))

def parser : ByteGrammar Recipes := do
  let ss ← Affixes.parser
  let ops ← counted Recipe.parser 255
  let ps ← many (le 2) (required ops)
  let g : Recipes := ⟨ss,ops,ps⟩
  if g.refs then return g else reject

theorem canonical : Canonical parser Valid put := by
  intro g bs
  have opsOk := Recipe.canonical.count (by decide : 255 < 256)
  constructor
  · rintro ⟨s,a,_,pool,⟨ops,b,_,list,⟨ps,c,_,params,guard,rfl⟩,rfl⟩,rfl⟩
    obtain ⟨valid,rfl⟩ := (Affixes.canonical ..).mp pool
    obtain ⟨⟨size,_⟩,rfl⟩ := (opsOk ..).mp list
    obtain ⟨num,small,rfl⟩ := (le_canonical 2).list.mp params
    dsimp only at guard
    split at guard
    next legal =>
      obtain ⟨rfl,rfl⟩ := guard
      rw [List.append_nil]
      exact ⟨⟨valid,Nat.lt_succ_of_le size,num,small,legal⟩,rfl⟩
    next => contradiction
  · rintro ⟨⟨valid,lt,num,small,legal⟩,rfl⟩
    have pool := (Affixes.canonical g.strings _).mpr ⟨valid,rfl⟩
    have list := (opsOk g.ops _).mpr ⟨⟨Nat.le_of_lt_succ lt,by simp⟩,rfl⟩
    have params : (many (le 2) (required g.ops)).accepts g.params (g.params.flatMap (little 2)) :=
      (le_canonical 2).list.mpr ⟨num,small,rfl⟩
    exact ⟨_,_,_,pool,⟨_,_,_,list,finish params
      (by simp only [show Recipes.mk g.strings g.ops g.params = g from rfl,legal,↓reduceIte]
          exact pure_ok _),rfl⟩,rfl⟩

def instantiate (g : Recipes) (v : Recipe × Nat) : Transform :=
  let r := v.1
  ⟨g.entries[r.pre.toNat]?.getD [],
    (sharedAction r.id.toNat (g.parameter v.2)).getD .identity,
    g.entries[r.post.toNat]?.getD []⟩

def expand (g : Recipes) := (g.ops.zipIdx.map g.instantiate).toArray

theorem expand_size (g : Recipes) : g.expand.size = g.ops.length := by simp [expand]

theorem expand_at (g : Recipes) {i : Nat} {r : Recipe} (atIndex : g.ops[i]? = some r) :
    g.expand[i]? = some (g.instantiate (r,i)) := by
  simp [expand,List.getElem?_zipIdx,atIndex]

theorem shift_present {g : Recipes} (valid : g.Valid) {r : Recipe} {i : Nat}
    (op : g.ops[i]? = some r) (shift : r.shifts = true) :
    ∃ p, g.params[i]? = some p ∧ p < 65536 := by
  have any : g.ops.any Recipe.shifts = true := List.any_eq_true.mpr
    ⟨_,List.mem_of_getElem? op,shift⟩
  have eq := valid.2.2.1
  rw [required,ite_eq_left any] at eq
  have idx : i < g.params.length := eq.symm ▸ (List.getElem?_eq_some_iff.mp op).choose
  exact ⟨_,List.getElem?_eq_getElem idx,valid.2.2.2.1 _ (List.getElem_mem _)⟩

theorem no_defaults {g : Recipes} (valid : g.Valid) {v : Recipe × Nat}
    (occurs : v ∈ g.ops.zipIdx) :
    ∃ a b act, g.entries[v.1.pre.toNat]? = some a ∧ g.entries[v.1.post.toNat]? = some b ∧
      sharedAction v.1.id.toNat (g.parameter v.2) = some act ∧
      g.instantiate v = ⟨a,act,b⟩ := by
  obtain ⟨front,back,allowed,supported⟩ := valid.2.2.2.2 v occurs
  obtain ⟨a,hit⟩ := Recipe.op_exists allowed supported
  exact ⟨_,_,a,List.getElem?_eq_getElem front,List.getElem?_eq_getElem back,hit,
    by simp [instantiate,hit,front,back]⟩

theorem affix_limit {g : Recipes} (valid : g.Valid) {t : Transform} (mem : t ∈ g.expand) :
    t.lead.length + t.trail.length ≤ 510 := by
  obtain ⟨v,occurs,rfl⟩ := List.mem_map.mp (List.mem_toArray.mp mem)
  obtain ⟨a,b,_,pre,post,_,e⟩ := no_defaults valid occurs
  have u := (Affixes.limit valid.1).2.2 a (List.mem_of_getElem? pre)
  have v := (Affixes.limit valid.1).2.2 b (List.mem_of_getElem? post)
  rw [e]
  exact Nat.add_le_add u v

end Recipes
end RCompress.Shared
