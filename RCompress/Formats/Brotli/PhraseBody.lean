import RCompress.Formats.Brotli.WirePacket

namespace RCompress.Brotli.Encode
open Wire LZ

variable {lim : Limits} {prior xs : Bytes} {ps : List Phrase} {packets : List Packet}
  {p : Distances} {ts : Trees} {bs : Books} {t : Recent} {e : Environment} {h : History}

theorem meaning_body (room : lim.window ≤ e.window)
    (path : Meaning lim prior ps xs) (past : h.bytes.toList = prior)
    (sched : Schedule p h.recent ps packets t) (live : ∀ q ∈ packets, Compatible bs ts q) :
    ∃ out, Body e (ts.coding p) {} h xs.length out (data p bs packets) ∧
      out.bytes.toList = prior ++ xs ∧ out.recent = t := by
  induction path generalizing h packets t with
  | nil h0 =>
    cases sched
    exact ⟨h,.endBlock rfl,by rw [past,List.append_nil],rfl⟩
  | @literals prior xs nonempty =>
    cases sched with
    | cons spell later =>
      cases later
      cases spell with
      | @tail _ n hide ok =>
        let op := Instruction.mk xs none {}
        have last := ending ok (live _ (List.mem_cons_self ..)) e h p
        have size : (h.put xs).bytes.size = h.bytes.size+xs.length := by simp [History.put]
        have done : Body e (ts.coding p) {} (h.put xs)
            (xs.length-((h.put xs).bytes.size-h.bytes.size)) (h.put xs) [] := by
          rw [size,Nat.add_sub_cancel_left,Nat.sub_self]
          exact .endBlock rfl
        have made := Body.command (op := op) nonempty last (show True from trivial) rfl
          (Nat.le_of_eq size) done
        exact ⟨_,made,by rw [History.put_list,past],rfl⟩
  | @copy prior ins distance len bytes ps tail range produced copy rest ih =>
    cases sched with
    | @cons _ next _ _ pkt _ qs spelled after =>
      obtain ⟨first,others⟩ := List.forall_mem_cons.mp live
      cases spelled with
      | @back _ _ _ hide index valid indexOK reuse =>
        let mid := h.put ins
        let finish := History.mk (mid.bytes.toList ++ bytes).toArray (h.recent.record index.code distance)
        have start : mid.bytes.toList = prior ++ ins := by rw [History.put_list,past]
        have history : finish.bytes.toList = prior ++ ins ++ bytes := by
          simp only [finish,start]
        obtain ⟨finalHistory,accepted,total,last⟩ := ih history after others
        have positive := range.2.1
        have remains : ins.length < (ins ++ (bytes ++ tail)).length := by
          rw [List.length_append,List.length_append];omega
        obtain ⟨ctx,read⟩ := linked remains valid first indexOK reuse e
        let op := Instruction.mk ins (some ⟨index.code,distance,len,ctx⟩) {}
        have applied : Applies e h op finish := by
          have localBound : distance ≤ mid.available e.window := by
            have enough : distance ≤ mid.bytes.size := by
              have before := copy.2.1
              rw [← start,Array.length_toList] at before;exact before
            exact Nat.le_min.mpr ⟨Nat.le_trans range.1 room,enough⟩
          exact CopySpec.localCopy (out := bytes) localBound (by rwa [start]) produced
            List.toList_toArray
        have endSize : finish.bytes.size = h.bytes.size + ins.length + bytes.length := by
          simp [finish,mid,History.put,Nat.add_assoc]
        have nextBody : Body e (ts.coding p) op.categories finish
            ((ins ++ (bytes ++ tail)).length - (finish.bytes.size-h.bytes.size))
            finalHistory (data p bs qs) := by
          rw [endSize,List.length_append,List.length_append,
            show ins.length+(bytes.length+tail.length) -
              (h.bytes.size+ins.length+bytes.length-h.bytes.size) = tail.length by omega]
          exact accepted
        have cap : finish.bytes.size ≤ h.bytes.size+(ins ++ (bytes ++ tail)).length := by
          rw [List.length_append,List.length_append];omega
        have made := Body.command (op := op) (by omega) read positive applied cap nextBody
        exact ⟨_,made,by rw [total];simp [List.append_assoc],last⟩

end RCompress.Brotli.Encode
