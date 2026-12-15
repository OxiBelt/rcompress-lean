import RCompress.Formats.Container.TileEnvelope

namespace RCompress.Container.Tiles.Blocks.Restart.Menu

structure Row where
  config : Envelope.Config
  bits : Nat
  groups : Nat
  runs : Nat
  longest : Nat
  deriving DecidableEq, BEq, Repr

def dominates (a b : Row) :=
  a.bits ≤ b.bits ∧ a.groups ≤ b.groups ∧ a.config.depth ≤ b.config.depth ∧
    (a.bits < b.bits ∨ a.groups < b.groups ∨ a.config.depth < b.config.depth)

instance (a b : Row) : Decidable (dominates a b) := by unfold dominates;infer_instance

def frontier (xs : List Row) := xs.filter fun r => !xs.any (fun x => decide (dominates x r))

def efficient (xs : List Row) (x : Row) := x ∈ xs ∧ ∀ y ∈ xs, ¬dominates y x

theorem member {xs : List Row} {x : Row} : x ∈ frontier xs ↔ efficient xs x := by
  simp [frontier,efficient,List.any_eq_false]

theorem trans {a b c : Row} (ab : dominates a b) (bc : dominates b c) : dominates a c := by
  unfold dominates at *
  omega

theorem witness (xs : List Row) (x : Row) (has : x ∈ xs) :
    ∃ y ∈ frontier xs, y = x ∨ dominates y x := by
  induction k : x.bits+x.groups+x.config.depth using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases worse : ∃ y ∈ xs, dominates y x
    · obtain ⟨y,hit,dom⟩ := worse
      have lt : y.bits+y.groups+y.config.depth < n := by unfold dominates at dom;omega
      obtain ⟨z,valid,proof⟩ := ih _ lt y hit rfl
      exact ⟨z,valid,.inr (proof.elim (fun h => h.symm ▸ dom) (fun h => trans h dom))⟩
    · exact ⟨x,member.mpr ⟨has,fun y hit dom => worse ⟨y,hit,dom⟩⟩,.inl rfl⟩

def merged (classes : List (List Row)) := frontier (classes.flatMap frontier)

theorem fold_eq (classes : List (List Row)) (x : Row) :
    x ∈ merged classes ↔ efficient classes.flatten x := by
  have sub : classes.flatMap frontier ⊆ classes.flatten := by
    intro y mem
    obtain ⟨gs,seen,hit⟩ := List.mem_flatMap.mp mem
    exact List.mem_flatten.mpr ⟨_,seen,(member.mp hit).1⟩
  rw [merged,member]
  constructor
  · rintro ⟨has,never⟩
    refine ⟨sub has,?_⟩
    intro y hit bad
    obtain ⟨gs,seen,inClass⟩ := List.mem_flatten.mp hit
    obtain ⟨z,live,same⟩ := witness _ _ inClass
    apply never z (List.mem_flatMap.mpr ⟨gs,seen,live⟩)
    rcases same with rfl|le
    · exact bad
    · exact trans le bad
  · rintro ⟨hit,unbeaten⟩
    obtain ⟨gs,seen,inClass⟩ := List.mem_flatten.mp hit
    exact ⟨List.mem_flatMap.mpr ⟨gs,seen,member.mpr ⟨inClass,fun y h =>
      unbeaten y (List.mem_flatten.mpr ⟨_,seen,h⟩)⟩⟩,fun y h => unbeaten y (sub h)⟩

end RCompress.Container.Tiles.Blocks.Restart.Menu

namespace RCompress.Container.Tiles.Blocks.Restart.Menu

def row (w : Nat) (p : Envelope.Config) (groups : List Word) (base : Nat)
    (rates : Prepared.Rates) : Row :=
  let state := groups.foldl (Prepared.step rates) Fifo.start
  let rs := Fifo.extract groups.reverse state.size [] state.best.starts
  ⟨p,14+w+(base+state.best.bits),groups.length,rs.length,
    (rs.map List.length).foldl max 0⟩

def score (w : Nat) (ts : Word) (p : Envelope.Config) :=
  let groups := pack p.cap ts
  row w p groups (payload p.cap groups) (Prepared.setup p.cap p.depth)

def measured (w : Nat) (p : Envelope.Config) (rs : Plan) : Row :=
  ⟨p,(Envelope.write w p rs).length,rs.flatten.length,rs.length,(rs.map List.length).foldl max 0⟩

theorem exact {p : Envelope.Config} (ok : p.Valid) (w : Nat) (ts : Word) :
    score w ts p = measured w p (Prepared.plan p.cap p.depth ts) := by
  let xs := pack p.cap ts
  have active : ∀ g ∈ xs, 0 < span g := fun g h => (admissible ok.1 ts g h).1
  have h := Fifo.best ok.1 ok.2.2.1 active
  have equal : fees p.cap p.depth (Prepared.plan p.cap p.depth ts) =
      (xs.foldl (Prepared.step (Prepared.setup p.cap p.depth)) Fifo.start).best.bits := by
    rw [Prepared.selected ok.1 ok.2.2.1,Prepared.walk ok.1 _ _ active]
    exact h.amount
  obtain ⟨legal,flat,_⟩ := Prepared.optimal ok.1 ok.2.2.1 ts
  have small : Slices p.depth (Prepared.plan p.cap p.depth ts) :=
    fun g mem => (legal g mem).2
  rw [measured,Envelope.write,List.length_append,Envelope.size,decompose ok.1 small,equal,flat]
  rfl

def configs : List (List Envelope.Config) :=
  (List.range' 4 100).map fun c =>
    (List.range' 1 128).map fun d => ⟨c,d⟩

theorem configured (p : Envelope.Config) : p ∈ configs.flatten ↔ p.Valid := by
  obtain ⟨c,d⟩ := p
  simp only [configs,List.mem_flatten,List.mem_map,List.mem_range',Nat.one_mul,
    Envelope.Config.Valid]
  constructor
  · rintro ⟨cs,⟨k,⟨a,lt,eq⟩,rfl⟩,m⟩
    simp only [List.mem_map,List.mem_range',Nat.one_mul,Envelope.Config.mk.injEq] at m
    obtain ⟨e,⟨b,le,s⟩,rfl,rfl⟩ := m
    omega
  · rintro ⟨lo,hi,yes,le⟩
    refine ⟨_,⟨c,⟨c-4,by omega,by omega⟩,rfl⟩,?_⟩
    exact List.mem_map.mpr ⟨d,List.mem_range'.mpr ⟨d-1,by omega,by omega⟩,rfl⟩

end RCompress.Container.Tiles.Blocks.Restart.Menu

namespace RCompress.Container.Tiles.Blocks.Restart.Menu

def block (w : Nat) (ts : Word) (c : Nat) : List Row :=
  let groups := pack c ts
  let base := payload c groups
  let a := shortWidth c
  let b := longWidth c
  let full := fixedWidth c
  (List.range' 1 128).map fun d =>
    let h := width d
    row w ⟨c,d⟩ groups base ⟨d,h+(full-a),h+(full-b)⟩

def survey (w : Nat) (ts : Word) := (List.range' 4 100).map (block w ts)
def menu (w : Nat) (ts : Word) := merged (survey w ts)

theorem profile (w : Nat) (ts : Word) :
    (survey w ts).flatten = configs.flatten.map (score w ts) := by
  rw [List.map_flatten]
  simp only [survey,configs,List.map_map,Function.comp_def]
  rfl

theorem sampled (w : Nat) (ts : Word) (r : Row) :
    r ∈ (survey w ts).flatten ↔ ∃ p : Envelope.Config, p.Valid ∧ score w ts p = r := by
  simp only [profile,List.mem_map,configured]

theorem covers {p : Envelope.Config} (ok : p.Valid) {ts : Word} {rs : Plan}
    (valid : Slices p.depth rs) (same : rs.flatten = pack p.cap ts) {w : Nat} {r : Row}
    (le : dominates (measured w p rs) r) : dominates (score w ts p) r := by
  have best := Envelope.minimal (w := w) ok valid same
  have eq := (Prepared.optimal ok.1 ok.2.2.1 ts).2.1
  rw [exact ok]
  simp only [dominates,measured,eq,same] at le ⊢
  omega

theorem Pareto (w : Nat) (ts : Word) (r : Row) :
    r ∈ menu w ts ↔ (∃ p : Envelope.Config, p.Valid ∧ score w ts p = r) ∧
      ∀ p : Envelope.Config, p.Valid → ∀ rs, Slices p.depth rs →
        rs.flatten = pack p.cap ts → ¬dominates (measured w p rs) r := by
  rw [menu,fold_eq,efficient,sampled]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro all p valid rs validCuts same better
    exact all _ ((sampled ..).mpr ⟨p,valid,rfl⟩) (covers valid validCuts same better)
  · intro all row existsRow
    obtain ⟨p,valid,rfl⟩ := (sampled ..).mp existsRow
    obtain ⟨legal,flat,_⟩ := Prepared.optimal valid.1 valid.2.2.1 ts
    rw [exact valid]
    exact all _ valid _ (fun g hit => (legal g hit).2) flat

end RCompress.Container.Tiles.Blocks.Restart.Menu

namespace RCompress.Container.Tiles.Blocks.Restart.Menu

theorem realized {w : Nat} {ts : Word} (fits : span ts < 2^w) {r : Row}
    (kept : r ∈ menu w ts) :
    ∃ bs, Envelope.encode w r.config ts = some bs ∧ bs.length = r.bits ∧
      ∀ tail, Envelope.decode w (bs++tail) = some (ts,tail) := by
  obtain ⟨p,v,rfl⟩ := ((Pareto ..).mp kept).1
  rw [exact v]
  have hit := Envelope.always v fits
  exact ⟨_,hit,rfl,Envelope.inverse hit⟩

end RCompress.Container.Tiles.Blocks.Restart.Menu
