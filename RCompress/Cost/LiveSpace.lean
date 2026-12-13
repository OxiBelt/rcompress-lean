import RCompress.Cost.LiveTransition

namespace RCompress.Zstd.FSE.Compact
open Wire

inductive Walk : Point → Nat → Point → Prop
  | here (s) : Walk s 0 s
  | more {s u t n} : s.step = .advance u → Walk u n t → Walk s (n+1) t

variable {n m i k : Nat} {s u t : Point} {xs : Bits}

theorem progressPoint (hit : s.step = .advance t) : Moves s t := by
  have ok := agrees s;rw [hit] at ok;exact ok

theorem bounds (path : Walk s i t) :
    s.decode = t.decode ∧ t.credit ≤ s.credit ∧
      t.start+t.slots = s.start+s.slots ∧ i+t.slots ≤ s.slots ∧
      i+t.bits.length ≤ s.bits.length := by
  induction path with
  | here => simp
  | more step _ ih =>
    obtain ⟨eq,bound,total,decrease,consumed⟩ := progressPoint step
    obtain ⟨parse,b,full,smaller,short⟩ := ih
    exact ⟨eq.trans parse,by omega,full.trans total,by omega,by omega⟩

theorem peak (path : Walk ⟨m,0,[],k,xs⟩ i t) :
    t.rev.length ≤ m ∧ t.start ≤ k ∧ i ≤ min k xs.length := by
  obtain ⟨_,live,room,steps,size⟩ := bounds path
  simp only [Point.credit,List.length_nil] at live room steps size
  omega

def finish (s : Point) (count : Nat) : Point × Nat :=
  match _hit : s.step with
  | .halt _ => (s,count)
  | .advance next => finish next (count+1)
termination_by s.slots
decreasing_by exact (progressPoint _hit).progress

theorem complete (s : Point) (k : Nat) :
    ∃ i, Walk s i (finish s k).1 ∧ (finish s k).2 = k+i ∧
      (finish s k).1.step = .halt s.decode := by
  rw [finish];split
  next result hit =>
    have ok := agrees s
    rw [hit] at ok
    have same : s.decode = result := ok
    exact ⟨0,.here _,rfl,by rw [same];exact hit⟩
  next next hit =>
    obtain ⟨i,path,len,done⟩ := complete next (k+1)
    exact ⟨i+1,.more hit path,by omega,by rw [(progressPoint hit).decode];exact done⟩
termination_by s.slots
decreasing_by rename_i seen;exact (progressPoint seen).progress

end RCompress.Zstd.FSE.Compact
