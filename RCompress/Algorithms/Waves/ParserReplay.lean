import RCompress.Algorithms.Waves.DirectSearch
import RCompress.Checksum.Adler
import RCompress.Checksum.CRC

namespace RCompress.LZ.Wave.Joint.Solution

variable {σ τ α : Type}

def replay (emit : α → UInt8 → α) (w cap : Nat) (h : Bytes) (s : α)
    (x : Solution σ τ) : Option α :=
  let q : Rebase.Policy.Choice := ⟨cap,x.price.2,x.tasks w cap⟩
  Rebase.Buffer.finish (Rebase.Buffer.run emit [Direct.mode w] h x.tokens q s)

theorem output (emit : α → UInt8 → α) (s : α) {g : Tariff σ τ} {domain : Domain}
    {w cap : Nat} {x : Solution σ τ} (ok : Real g domain w cap x)
    {p : Limits} {h out : Bytes} (valid : Expands p h x.tokens out) :
    x.replay emit w cap h s = some (out.foldl emit s) := by
  obtain ⟨_,_,_,program,legal,_⟩ := ok
  have full := Rebase.Buffer.complete emit s legal program.bounded (program.read valid)
  simp only [replay,Rebase.Buffer.run,Shortcut.Bands.fused,full]
  rfl

theorem width {w : Nat} {xs : List Op} {tasks : List Task}
    (ok : Schedule [Direct.mode w] xs tasks) : ∀ t ∈ tasks, t.lanes ≤ w := by
  induction ok with
  | nil => simp
  | issue yes valid _ ih =>
    obtain rfl := List.mem_singleton.mp yes
    exact List.forall_mem_cons.mpr ⟨valid.2.1,ih⟩

end RCompress.LZ.Wave.Joint.Solution

namespace RCompress.LZ.Wave.Joint.Work

variable {σ τ α : Type} [DecidableEq σ] {g : Tariff σ τ} {j : Work}
    {x : Solution σ τ}

theorem delivered (wide : 0 < j.width) (hit : x ∈ j.solve g)
    (emit : α → UInt8 → α) (s : α) :
    x.replay emit j.width j.cap j.history s = some (j.source.foldl emit s) := by
  have ok := (j.valid g wide).valid _ hit
  exact x.output emit s ok (j.sound _ ok.1)

theorem certified (wide : 0 < j.width) (hit : x ∈ j.solve g) :
    x.code.tags.length = x.tokens.length ∧
    x.tokens.length ≤ j.source.length ∧ g.close x.code = some x.price.1 ∧
    (x.tasks j.width j.cap).length = x.price.2 ∧
    Rebase.Buffer.Meets [Direct.mode j.width] j.cap j.history
      (Shortcut.program j.cap x.tokens) (x.tasks j.width j.cap) (j.width-1) := by
  have ok := (j.valid g wide).valid _ hit
  obtain ⟨inside,code,price,ops,legal,amount⟩ := ok
  have raw := j.sound x.tokens inside
  refine ⟨Tariff.tags code,raw.progress,price,amount,?_⟩
  rw [Rebase.Buffer.exact legal ops.bounded (ops.read raw),Rebase.Buffer.bound]
  intro t mem
  have h := Solution.width legal t mem
  omega

end RCompress.LZ.Wave.Joint.Work

namespace RCompress.LZ.Wave.Joint.Work

abbrev Checks := Adler.Pair × CRC.Word × BitVec 32

def checkStep (q : Checks) (x : UInt8) : Checks :=
  (Adler.step q.1 x,CRC.update q.2.1 x,q.2.2+1)

def values (q : Checks) :=
  (Adler.value q.1,(q.2.1 ^^^ CRC.init).toNat,q.2.2.toNat)

theorem folded (v : Bytes) (a : Adler.Pair) (c : CRC.Word) (n : BitVec 32) :
    v.foldl checkStep (a,c,n) = (Adler.run a v,CRC.run c v,n+BitVec.ofNat 32 v.length) := by
  induction v generalizing a c n with
  | nil => simp [Adler.run,CRC.run]
  | cons x v ih =>
    rw [List.foldl_cons,checkStep,ih,CRC.update_eq,List.length_cons]
    simp only [Adler.run,CRC.run,List.foldl_cons,BitVec.ofNat_add]
    rw [BitVec.add_assoc,BitVec.add_comm 1]
    rfl

theorem checks {σ τ : Type} [DecidableEq σ] {g : Tariff σ τ} {j : Work}
    (wide : 0 < j.width) {x : Solution σ τ} (hit : x ∈ j.solve g) :
    (x.replay checkStep j.width j.cap j.history (Adler.start,CRC.init,0)).map values =
      some (Adler.digest j.source,CRC.digest j.source,j.source.length % 2^32) := by
  rw [delivered wide hit,folded]
  simp [values,Adler.digest,CRC.digest]

end RCompress.LZ.Wave.Joint.Work
