import RCompress.Formats.Zstd.HeaderRange
import RCompress.Formats.Zstd.GridRobust

namespace RCompress.Zstd.Retarget

def Plan.policy (a : Plan) := noSegment (preserve a.original.content)

def Plan.chosen (a : Plan) := encode a.request (disclosureForm a.original)

def Plan.migrate (a : Plan) :=
  if a.request.need ≤ httpMax then some (a.emit a.chosen) else none

def internet (r : Option WindowRule) : Goal := ⟨httpMax,r⟩

variable {p : Policy} {mode : Option WindowRule} {xs out : Bytes} {a : Plan}

theorem admissible (ok : Records p (internet mode) xs out a) :
    Feasible a.request (disclosureForm a.original) ↔ a.request.need ≤ httpMax := by
  obtain ⟨cap,id,field⟩ := ok.bounds
  change a.request.cap = httpMax at cap
  refine ⟨fun h => by have := h.2.2.2; omega,fun le => ?_⟩
  have small := Grid.at_http.mpr le
  have multi : (disclosureForm a.original).single = false := by
    simp only [disclosureForm]; split <;> rfl
  refine ⟨id,field,.inr (by omega),?_⟩
  simp only [target,multi,Bool.false_eq_true,↓reduceIte,cap]
  exact ⟨Grid.enough _,Nat.le_trans (Grid.monotone small) (Nat.le_of_eq Grid.http)⟩

theorem fixed_menu (ok : Records p (internet mode) xs out a) :
    menu a.request a.policy =
      if a.request.need ≤ httpMax then [a.chosen] else [] := by
  have eq : multi a.policy = disclosureForm a.original := by
    cases c : a.original.content <;> simp [multi,Plan.policy,noSegment,preserve,
      disclosureForm,c,Form.single] <;> decide
  have on : a.policy (disclosureForm a.original) = true := by
    cases c : a.original.content <;> simp [Plan.policy,noSegment,preserve,
      disclosureForm,c,Form.single] <;> decide
  have off : a.policy .segment = false := by simp [Plan.policy,noSegment,Form.single]
  rw [menu,eq]
  simp only [List.filterMap_cons,List.filterMap_nil,option,off,Bool.false_eq_true,
    false_and,↓reduceIte,on,true_and,admissible ok]
  by_cases small : a.request.need ≤ httpMax <;> simp [small,Plan.chosen]

theorem fixed_frontier (ok : Records p (internet mode) xs out a) :
    a.headers a.policy =
      if a.request.need ≤ httpMax then [a.chosen] else [] := by
  simp only [Plan.headers,frontier,fixed_menu ok]
  split <;> simp [efficient]

theorem impossible (ok : Records p (internet mode) xs out a)
    (bad : httpMax < a.request.need) (allow : Forms) : a.headers allow = [] := by
  have cap : a.request.cap = httpMax := ok.bounds.1
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r mem
  obtain ⟨⟨_,_,_,_,_,_,_,lo,hi⟩,_⟩ := selected (List.mem_filter.mp mem).1
  omega

theorem deliver (ok : Records p (internet mode) xs out a) (le : a.request.need ≤ httpMax)
    {rule : WindowRule} (want : (internet mode).requires rule) :
    Stream ((internet mode).apply p rule) (a.emit a.chosen) out ∧
      a.chosen.meaning.window = windowSize (Grid.ceiling a.request.need) ∧
      a.chosen.meaning.content = a.original.content ∧
      a.chosen.desc.single = false := by
  have mem : a.chosen ∈ a.headers a.policy := by simp [fixed_frontier ok,le]
  have yes := (admissible ok).mpr le
  have single : (disclosureForm a.original).single = false := by
    simp only [disclosureForm]; split <;> rfl
  refine ⟨(ok.output mem want).1,?_,?_,single⟩
  · rw [Plan.chosen,encode_window yes.2.1,target,single]; rfl
  · have recorded : lengthOK a.original.content a.request.count := by
      obtain ⟨z,body,tr,head,_,_,_,same,sourceOk,got⟩ := ok
      obtain ⟨q,e,sz,_⟩ := complete sourceOk (internet mode)
      rw [got,Option.some.injEq] at e
      subst q
      rw [← same,sz]
      cases sourceOk.2.2 with
      | standard _ _ _ len _ => exact len
    rw [Plan.chosen,(sound yes).2.2.1,disclosureForm]
    rcases recorded with h|h <;> rw [h] <;> rfl

end RCompress.Zstd.Retarget
