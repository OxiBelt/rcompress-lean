import RCompress.Experiments.HttpBoundary

namespace RCompress.Zstd.Retarget

theorem passed {p : Policy} {mode : Option WindowRule} {k : Nat} {xs : Bytes} {a : Plan}
    (checked : Dispatch.checked p (internet mode) k xs = some a) :
    ∃ out, Records p (internet mode) xs out a ∧ out.length ≤ k ∧
      (if a.request.need ≤ httpMax then
        a.migrate = some (a.emit a.chosen) ∧
        (∀ rule, (internet mode).requires rule →
          Stream ((internet mode).apply p rule) (a.emit a.chosen) out)
      else a.migrate = none ∧ ∀ allow, a.headers allow = []) := by
  rw [Dispatch.checked_eq] at checked
  obtain ⟨out,record,le⟩ := checked_iff.mp checked
  refine ⟨out,record,le,?_⟩
  split
  next small =>
    exact ⟨by simp [Plan.migrate,small],fun _ req => (deliver record small req).1⟩
  next large =>
    exact ⟨by simp [Plan.migrate,large],impossible record (by omega)⟩

namespace Boundary

def permits (dictionary : Bool) (mode : Option WindowRule) : Bool :=
  mode == some (if dictionary then WindowRule.rfc else .inclusive)

theorem witness (dict : Bool) (mode : Option WindowRule) :
    ∃ a out, Dispatch.checked (policy dict) (internet mode) (httpMax+3) (source dict) = some a ∧
      Records (policy dict) (internet mode) (source dict) out a ∧ out.length = httpMax+3 ∧
      (if permits dict mode then
        (a.migrate = some (a.emit a.chosen) ∧
          a.chosen.meaning.window = httpMax ∧
          ∀ rule, (internet mode).requires rule →
            Stream ((internet mode).apply (policy dict) rule) (a.emit a.chosen) out)
       else a.migrate = none ∧ ∀ allow, a.headers allow = []) := by
  have obs : inspectAt dict mode =
      some ((if permits dict mode then httpMax else httpMax+1),httpMax+3) := by
    obtain ⟨a,b,c,d,e,f⟩ := readings
    cases dict <;> rcases mode with _ | (_ | _) <;>
      simp only [inspectAt] at * <;> first | exact a | exact b | exact c | exact d | exact e | exact f
  obtain ⟨a,got,eq⟩ := Option.map_eq_some_iff.mp obs
  obtain ⟨floor,size⟩ := Prod.mk.inj eq
  obtain ⟨out,record,_,answer⟩ := passed got
  have len : a.request.count = out.length := by
    obtain ⟨z,body,tr,_,_,_,_,_,ok,h⟩ := record
    obtain ⟨_,e,n,_⟩ := complete ok (internet mode)
    rw [h] at e
    cases e
    exact n
  refine ⟨a,out,got,record,len.symm.trans size,?_⟩
  split
  next yes =>
    rw [ite_eq_left yes] at floor
    rw [ite_eq_left (Nat.le_of_eq floor)] at answer
    obtain ⟨rule,want⟩ := (internet mode).nonempty
    have win := (deliver record (Nat.le_of_eq floor) want).2.1
    rw [floor,← Grid.http,Grid.retract] at win
    exact ⟨answer.1,win,answer.2⟩
  next no =>
    rw [ite_eq_right no] at floor
    rw [ite_eq_right (by omega : ¬a.request.need ≤ httpMax)] at answer
    exact answer

end Boundary
end RCompress.Zstd.Retarget
