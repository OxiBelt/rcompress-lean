import RCompress.Formats.Zstd.Joint.PhysicalMenu

namespace RCompress.Zstd.Joined.Stored.Wire
open LZ LZ.Wave LZ.Wave.Joint

/-- The plain side includes all raw and run alternatives with any legal
    direct partition. Physical already ranges over all compressed plans. -/
def Available (r : Request) (p : Price) :=
  (∃ b, Plain b r.source ∧ b.Valid 131072 ∧ b.bytes.length = p.1 ∧
    ∃ us, Schedule [Direct.mode r.width] (Direct.Immediate.ops r.source) us ∧ us.length = p.2) ∨
  (∃ q, Physical r q ∧ q.1 ≤ 131072 ∧ p = (3+q.1,q.2))

def options (s : Provider) (r : Request) := Project.prune (fee r) (menu s r)

variable {r : Request} {s : Provider} {q : Price} {a : Action}

theorem valid (wide : 0 < r.width) (small : r.source.length ≤ 131072) (hit : a ∈ menu s r) :
    Available r (fee r a) := by
  cases a with
  | plain =>
    have ⟨ok,num,_⟩ := Direct.Immediate.optimal wide r.source
    exact .inl ⟨_,select_plain true r.source,select_valid _ small,rfl,_,ok,num⟩
  | compressed x =>
    have row := (s.answer wide small).valid x (Stored.selected (contains.mp hit).1)
    exact .inr ⟨_,(realized (Compact.accurate small) r.work.sound row).1,fits small hit,rfl⟩

theorem plain_low (physical : Physical r q) : Direct.Immediate.issues r.width r.source ≤ q.2 := by
  obtain ⟨_,legal,_,_,prog,tasks,ok,len⟩ := physical
  rw [← len]
  exact Direct.Immediate.cheapest ok (Wave.size (prog.read legal))

theorem below (s : Provider) (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (deep : r.work.Full) (p : Price) (possible : Available r p) :
    ∃ a ∈ menu s r, Under (fee r a) p := by
  rcases possible with ⟨b,raw,_,bytes,us,ok,n⟩|⟨q,legal,_,rfl⟩
  · refine ⟨.plain,List.mem_cons_self,?_,?_⟩
    · exact Nat.le_trans (select_min raw true) (Nat.le_of_eq bytes)
    · exact Nat.le_trans (Direct.lower ok) (Nat.le_of_eq n)
  · by_cases keep : q.1 < (selectBlock true r.source).payload.length
    · have all := Compact.global deep (s.answer wide small)
      obtain ⟨x,hit,a,b⟩ := Project.covers view (Stored.covers (Compact.accurate small) all) legal
      exact ⟨.compressed x,contains.mpr ⟨hit,Nat.lt_of_le_of_lt a keep⟩,
        Nat.add_le_add_left a _,b⟩
    · exact ⟨.plain,List.mem_cons_self,by rw [fee,Block.length];dsimp;omega,plain_low (q := q) legal⟩

theorem frontier (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (deep : r.work.Full) :
    q ∈ (options s r).map (fee r) ↔ Project.Minimal (Available r) q :=
  Project.exact _ (fun _ h => valid wide small h) (below s wide small deep)

theorem admitted (hit : a ∈ options s r) : a ∈ menu s r :=
  ((Project.order (fee r)).basic _).valid _ hit

theorem baseline (s : Provider) (r : Request) :
    ∃ a ∈ options s r, Under (fee r a) (fee r .plain) :=
  ((Project.order (fee r)).basic (menu s r)).covers .plain List.mem_cons_self

end RCompress.Zstd.Joined.Stored.Wire
