import RCompress.Formats.Zstd.Dict.DictFormat

namespace RCompress.Zstd.Dict

def Content.high (c : Content) :=
  max c.repeats.first (max c.repeats.second c.repeats.third)

def Content.floor (c : Content) := c.high+1-(20+c.data.length)

theorem threshold (c : Content) (k : Nat) :
    c.admissible .rfc k ↔ c.bounds ∧ c.repeats.Positive ∧ c.floor ≤ k := by
  simp only [Content.admissible,Content.size,Content.high,Content.floor,repeatOK,Repeats.Positive]
  apply and_congr_right;intro _;omega

theorem portable (c : Content) (k : Nat) :
    c.admissible .inclusive k ↔ c.bounds ∧ c.repeats.Positive ∧ c.high ≤ c.data.length := by
  simp only [Content.admissible,Content.high,repeatOK,Repeats.Positive]
  apply and_congr_right;intro _;omega

variable {c : Content} {s z : Spelling} {menu : List Spelling} {r : WindowRule} {t : Tables}

theorem freely (ok : c.admissible .inclusive s.size) (r : WindowRule) (k : Nat) :
    c.admissible r k := by
  rw [portable] at ok
  cases r
  · rw [threshold];exact ⟨ok.1,ok.2.1,by unfold Content.floor;omega⟩
  · exact (portable ..).mpr ok

theorem upward {i j : Nat} (ok : c.admissible r i) (larger : i ≤ j) : c.admissible r j := by
  cases r
  · rw [threshold] at *
    exact ⟨ok.1,ok.2.1,Nat.le_trans ok.2.2 larger⟩
  · rw [portable] at *;exact ok

def candidates (rule : WindowRule) (c : Content) (menu : List Spelling) :=
  menu.filter fun s => decide (c.admissible rule s.size)

def best (rule : WindowRule) (c : Content) (menu : List Spelling) :=
  (candidates rule c menu).minOn? Spelling.size

theorem selected (got : best r c menu = some s) :
    s ∈ menu ∧ c.admissible r s.size ∧
    ∀ z ∈ menu, c.admissible r z.size → (c.emit s).length ≤ (c.emit z).length := by
  have present : candidates r c menu ≠ [] := by
    intro no
    rw [best,no] at got;contradiction
  rw [best,List.minOn?_eq_some_minOn present] at got
  cases got
  have seen : (candidates r c menu).minOn Spelling.size present ∈ candidates r c menu :=
    List.minOn_mem
  obtain ⟨mem,fit⟩ := (List.mem_filter (p := fun y : Spelling => decide (c.admissible r y.size))
    (as := menu)).mp seen
  refine ⟨mem,of_decide_eq_true fit,fun z hit ok => ?_⟩
  have valid : z ∈ candidates r c menu := List.mem_filter.mpr ⟨hit,decide_eq_true ok⟩
  have smaller := List.apply_minOn_le_of_mem (f := Spelling.size) valid
  rw [length,length];unfold Content.size;omega

theorem success (hit : z ∈ menu) (ok : c.admissible r z.size) :
    ∃ s, best r c menu = some s := by
  have present : z ∈ candidates r c menu := List.mem_filter.mpr ⟨hit,decide_eq_true ok⟩
  exact ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem present)⟩

theorem minimal (valid : ∀ z ∈ menu, Sends z t) (got : best r c menu = some s) :
    readDictionary r (c.emit s) = some (c.value t) ∧
    ∀ z ∈ menu, c.admissible r z.size → (c.emit s).length ≤ (c.emit z).length := by
  obtain ⟨mem,ok,low⟩ := selected got
  exact ⟨dictionary_iff.mpr (pack (valid s mem) ok),low⟩

end RCompress.Zstd.Dict
