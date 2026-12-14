import RCompress.Formats.Shared.GroupCatalog

namespace RCompress.Shared.Group
open Wire Brotli Resize Retention Common

def Record.target (r : Record) (c : Nat) : Window :=
  ⟨r.client.choose c,r.report.source.large⟩

variable {s : Standard} {large : Bool} {f : File} {dict : Bytes} {inputs : List Input}
  {b : Batch} {r : Record} {c j : Nat} {m : Use}

theorem Record.Valid.traced (yes : r.Valid s f) :
    ∃ h bs ss mark,
    Tracked (environment s.context (f.compile s) r.report.source) r.report.source.wire.length
      {} h bs ss mark ∧ r.input.bytes = pack (r.report.source.wire++bs) ∧
    r.decoded = h.bytes.toList ∧
    r.client = Client.source r.client.initial r.client.cap f.lz.length ss := by
  obtain ⟨_,_,_,_,_,_,run,bytes,shape,budget,_⟩ := yes
  refine ⟨_,_,_,_,run,shape,bytes,?_⟩
  simp only [client,Client.source,accumulate_eq,File.compile,List.size_toArray,
    budget,Window.size,Retention.size]

theorem Record.Valid.client_ok (yes : r.Valid s f) : r.client.Valid f.lz.length := by
  obtain ⟨_,_,_,_,_,_,_,eq⟩ := yes.traced
  have win := yes.2.1
  have hi : r.client.initial ≤ r.client.cap := by
    have upper := win.2
    cases mode : r.report.source.large <;> simp [client,Selection.ceiling,mode] at upper ⊢
    all_goals exact upper
  have top : r.client.cap ≤ 62 := by
    simp only [client,Selection.ceiling]; split <;> decide
  rw [eq]
  exact Client.source_valid win.1 hi top _ _

theorem Record.Valid.admits (yes : r.Valid s f) (fit : r.client.Has f.lz.length c) :
    r.report.Admits (f.compile s) true (r.target c) (f.lz.length-c) := by
  obtain ⟨_,lo,hi,ok⟩ := (Client.least yes.client_ok fit).1
  refine ⟨⟨lo,?_⟩,rfl,?_,?_⟩
  · change _ ≤ Selection.ceiling r.report.source at hi
    cases mode : r.report.source.large <;> simp [target,Selection.ceiling,mode] at hi ⊢
    all_goals exact hi
  · simp [File.compile]
  · simp only [File.compile,List.size_toArray]
    exact ok

theorem Batch.Valid.support (yes : b.Valid s large dict inputs) :
    Common.Valid b.dictionary.lz.length b.clients := by
  intro client member
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp member
  exact (yes.2.2 _ mem).client_ok

def Batch.front (b : Batch) (m : Use) := Common.menu b.dictionary.lz.length b.clients m

theorem optimal (read : plan s large dict inputs = some b) :
    c ∈ b.front m ↔ Common.Efficient b.dictionary.lz.length b.clients m c :=
  menus (plan_iff.mp read).support

theorem approved (read : plan s large dict inputs = some b) (hit : c ∈ b.front m) :
    c ≤ b.dictionary.lz.length ∧
    (∀ r ∈ b.records, r.report.Admits (b.dictionary.compile s) true (r.target c)
        (b.dictionary.lz.length-c)) ∧
    Assignment b.dictionary.lz.length c b.clients (select b.clients c) := by
  have valid := plan_iff.mp read
  have supported := ((efficient_iff valid.support).mp ((optimal read).mp hit)).1
  refine ⟨supported.1,?_,realizes valid.support supported⟩
  exact fun r member => (valid.2.2 r member).admits
    (supported.2 _ (List.mem_map_of_mem member))

end RCompress.Shared.Group
