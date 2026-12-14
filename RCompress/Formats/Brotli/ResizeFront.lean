import RCompress.Formats.Brotli.ResizeCover

namespace RCompress.Brotli.Resize

deriving instance ReflBEq, LawfulBEq for Window

instance (p : Profile) (shared : Bool) (w : Window) : Decidable (p.Allows shared w) := by
  unfold Profile.Allows Window.Valid
  cases w.large <;> simp only [Bool.false_eq_true,↓reduceIte] <;> infer_instance

def menu (p : Profile) (shared : Bool) :=
  (options p).eraseDups.filter fun v => decide (p.Allows shared v)

def best (p : Profile) (shared : Bool) (bytes : Nat) : List Window :=
  let ws := menu p shared
  ws.filter fun w =>
    ws.all (fun v => decide ((bill p bytes v).NoWorse (bill p bytes w) →
      bill p bytes v = bill p bytes w))

def Available (p : Profile) (shared : Bool) (bytes : Nat) (c : Cost) :=
  ∃ w, p.Allows shared w ∧ c = bill p bytes w

variable {p : Profile} {shared : Bool} {w : Window}

theorem mem_menu : w ∈ menu p shared ↔ w ∈ options p ∧ p.Allows shared w := by
  rw [menu,List.mem_filter,List.mem_eraseDups,decide_eq_true_eq]

private theorem trim (xs : List Window) : xs.eraseDups.length ≤ xs.length := by
  cases xs with
  | nil => exact Nat.le_refl _
  | cons x xs =>
    rw [List.eraseDups_cons,List.length_cons,List.length_cons]
    exact Nat.succ_le_succ (Nat.le_trans (trim _) (List.length_filter_le ..))
termination_by xs.length
decreasing_by
  rw [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem four (p : Profile) (shared : Bool) (bytes : Nat) :
    (best p shared bytes).length ≤ 4 := by
  exact Nat.le_trans (List.length_filter_le ..)
    (Nat.le_trans (List.length_filter_le ..) (Nat.le_trans (trim _) (Nat.le_refl _)))

theorem exact (source : p.original.Valid shared) (bytes : Nat) (c : Cost) :
    c ∈ (best p shared bytes).map (bill p bytes) ↔
      Cost.Efficient (Available p shared bytes) c := by
  constructor
  · intro mem
    obtain ⟨w,hit,rfl⟩ := List.mem_map.mp mem
    obtain ⟨yes,top⟩ := List.mem_filter.mp hit
    refine ⟨⟨_,(mem_menu.mp yes).2,rfl⟩,?_⟩
    rintro _ ⟨b,ok,rfl⟩ cheap
    obtain ⟨a,inList,good,le⟩ := coverage source ok bytes
    have eq : bill p bytes a = bill p bytes w :=
      of_decide_eq_true (List.all_eq_true.mp top _ (mem_menu.mpr ⟨inList,good⟩)) (le.trans cheap)
    rw [eq] at le
    exact cheap.antisymm le
  · rintro ⟨⟨w,ok,rfl⟩,optimal⟩
    obtain ⟨a,inList,good,le⟩ := coverage source ok bytes
    have eq := optimal _ ⟨a,good,rfl⟩ le
    refine List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨mem_menu.mpr ⟨inList,good⟩,?_⟩,eq⟩
    apply List.all_eq_true.mpr
    intro b mem
    rw [decide_eq_true_eq,eq]
    exact optimal _ ⟨b,(mem_menu.mp mem).2,rfl⟩

theorem decodes {t : ContextTables} {d : Sources} {xs out : Bytes} {k lanes : Nat}
    (observed : capture t d shared k xs = some (p,out)) (choice : w ∈ best p shared xs.length) :
    decode t d shared k (emit p xs w lanes) = some out := by
  obtain ⟨ok,credit⟩ := sound observed
  have valid := (mem_menu.mp (List.mem_filter.mp choice).1).2
  exact decode_iff.mpr ⟨credit,(emit_eq ok valid lanes).1⟩

end RCompress.Brotli.Resize
