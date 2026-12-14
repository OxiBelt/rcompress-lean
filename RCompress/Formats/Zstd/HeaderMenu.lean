import RCompress.Formats.Zstd.CanonicalHeader
import RCompress.Core.Cost

namespace RCompress.Zstd.Retarget

abbrev Forms := Form → Bool

def preserve (content : Option Nat) : Forms := fun f =>
  match content with
  | none => f == .unknown
  | some _ => f != .unknown

def anyForm : Forms := fun _ => true
def noSegment (allow : Forms) : Forms := fun f => allow f && !f.single

def cost (r : RawHeader) : Cost := ⟨8*r.bytes.length,0,r.meaning.window⟩

def multi (allow : Forms) : Form := if allow .unknown then .unknown else .counted

def option (q : Request) (allow : Forms) (f : Form) :=
  if allow f = true ∧ Feasible q f then some (encode q f) else none

def menu (q : Request) (allow : Forms) :=
  [multi allow,.segment].filterMap (option q allow)

def Allowed (q : Request) (allow : Forms) (r : RawHeader) :=
  ∃ f, allow f = true ∧ Offers q f r

def Achieved (q : Request) (allow : Forms) (c : Cost) :=
  ∃ r, Allowed q allow r ∧ c = cost r

variable {q : Request} {allow : Forms} {f : Form} {r : RawHeader}

theorem two (q : Request) (allow : Forms) : (menu q allow).length ≤ 2 :=
  List.length_filterMap_le ..

theorem selected (mem : r ∈ menu q allow) :
    Allowed q allow r ∧ r.desc.unused = false := by
  obtain ⟨f,_,hit⟩ := List.mem_filterMap.mp mem
  unfold option at hit
  split at hit
  next ok =>
    cases hit
    exact ⟨⟨f,ok.1,sound ok.2⟩,rfl⟩
  next => contradiction

theorem choose_form (ok : Feasible q f) (enabled : allow f = true) :
    ∃ g ∈ [multi allow,.segment], allow g = true ∧ Feasible q g ∧
      target q g = target q f ∧ (encode q g).bytes.length ≤ (encode q f).bytes.length := by
  cases f with
  | unknown => exact ⟨.unknown,by simp [multi,enabled],enabled,ok,rfl,Nat.le_refl _⟩
  | segment => exact ⟨.segment,by simp,enabled,ok,rfl,Nat.le_refl _⟩
  | counted =>
    by_cases yes : allow .unknown = true
    · have fw : Feasible q .unknown := ⟨ok.1,.inl rfl,ok.2.2⟩
      refine ⟨.unknown,by simp [multi,yes],yes,fw,rfl,?_⟩
      rw [total,total]
      have zero : (encode q .unknown).desc.sizeBytes = 0 := by
        simp [encode,Descriptor.sizeBytes,sizeTag,Form.single]
      rw [zero,Nat.add_zero]
      exact Nat.le_add_right _ _
    · exact ⟨.counted,by simp [multi,yes],enabled,ok,rfl,Nat.le_refl _⟩

theorem cover (ok : Allowed q allow r) :
    ∃ best ∈ menu q allow, (cost best).NoWorse (cost r) := by
  obtain ⟨f,enabled,spec⟩ := ok
  obtain ⟨feasible,short,small⟩ := optimum spec
  obtain ⟨g,here,on,admit,price,le⟩ := choose_form feasible enabled
  have win := encode_window (q := q) admit.2.1
  exact ⟨encode q g,List.mem_filterMap.mpr
    ⟨g,here,by rw [option,ite_eq_left ⟨on,admit⟩]⟩,
    Nat.mul_le_mul_left _ (Nat.le_trans le short),Nat.le_refl _,by simp only [cost,win,price]; exact small⟩

def efficient (options : List RawHeader) (r : RawHeader) : Bool :=
  options.all fun s => decide ((cost s).NoWorse (cost r) → cost s = cost r)

def frontier (q : Request) (allow : Forms) :=
  let xs := menu q allow
  xs.filter (efficient xs)

theorem pareto (q : Request) (allow : Forms) (c : Cost) :
    c ∈ (frontier q allow).map cost ↔ Cost.Efficient (Achieved q allow) c := by
  let attainable := fun d => d ∈ (menu q allow).map cost
  have small : ∀ d, attainable d → Achieved q allow d := by
    intro d mem
    obtain ⟨r,inMenu,rfl⟩ := List.mem_map.mp mem
    exact ⟨r,(selected inMenu).1,rfl⟩
  have all : ∀ d, Achieved q allow d → ∃ e, attainable e ∧ e.NoWorse d := by
    rintro d ⟨r,ok,rfl⟩
    obtain ⟨s,mem,le⟩ := cover ok
    exact ⟨cost s,List.mem_map.mpr ⟨s,mem,rfl⟩,le⟩
  rw [← Cost.frontier_eq small all,frontier]
  constructor
  · intro mem
    obtain ⟨r,take,rfl⟩ := List.mem_map.mp mem
    obtain ⟨inMenu,nondom⟩ := List.mem_filter.mp take
    refine ⟨List.mem_map.mpr ⟨r,inMenu,rfl⟩,?_⟩
    intro d found
    obtain ⟨s,hit,rfl⟩ := List.mem_map.mp found
    exact of_decide_eq_true (List.all_eq_true.mp nondom s hit)
  · rintro ⟨mem,good⟩
    obtain ⟨r,inMenu,rfl⟩ := List.mem_map.mp mem
    refine List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨inMenu,?_⟩,rfl⟩
    exact List.all_eq_true.mpr fun s found =>
      decide_eq_true (good _ (List.mem_map.mpr ⟨s,found,rfl⟩))

end RCompress.Zstd.Retarget
