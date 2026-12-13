import RCompress.Pipeline.PacketWriter

namespace RCompress.Brotli.Encode.Packed
open Wire

variable {p : Distances} {r t : Recent} {ps : List Phrase} {qs : List Packet} {mode : Config}
  {bs : Books} {trees : Trees} {s : Writer}

theorem sent (normal : p.large = false) (book : Describes p bs trees)
    (sched : Schedule p r ps qs t) (on : ∀ q ∈ qs, Compatible bs trees q)
    (initial : Writer.Limited 64 s) :
    Writer.Limited 64 (send p bs s qs) ∧ (send p bs s qs).bits = s.bits ++ data p bs qs := by
  induction sched generalizing s with
  | nil => exact ⟨initial,(List.append_nil _).symm⟩
  | cons head _ ih =>
    obtain ⟨live,rest⟩ := List.forall_mem_cons.mp on
    obtain ⟨bounded,eq⟩ := scalar normal book head live initial.1
    obtain ⟨done,bits⟩ := ih rest bounded
    rw [send,List.foldl_cons,← send]
    refine ⟨done,?_⟩
    rw [bits,eq,List.append_assoc];rfl

theorem state_spec (w n : Nat) (sched : Schedule mode.params r ps qs t)
    (covered : Sends mode.params bs qs) :
    Writer.Limited 64 (state w mode n bs qs) ∧
    (state w mode n bs qs).bits = (Encode.normal w).wire ++ block mode n bs qs := by
  obtain ⟨trees,books,on⟩ := covered.wire
  let lead := prefixBits w mode n bs
  have cap := Writer.fit_all (xs := lead) (encode := Write.flag)
    (show Writer.Limited 64 {} from ⟨Writer.initial,Nat.zero_le _⟩)
    (fun b _ => ⟨Reservoir.ofBits_valid _,by change 1+7 ≤ 64;decide⟩)
  have head := (Writer.feed_ok (xs := lead) (encode := Write.flag) (limit := 64)
    Writer.initial (fun _ _ => Reservoir.ofBits_valid _)).2
  obtain ⟨safe,word⟩ := sent rfl books sched on cap
  refine ⟨safe,?_⟩
  have start : Writer.bits {} = [] := rfl
  rw [state,word,head,start]
  simp [Write.flag,lead,prefixBits,block,List.append_assoc]

theorem equivalent (w n : Nat) (sched : Schedule mode.params r ps qs t)
    (covered : Sends mode.params bs qs) :
    write w mode n bs qs = emit w mode n bs qs := by
  obtain ⟨ready,eq⟩ := state_spec w n sched covered
  rw [write,Writer.finish_eq ready.1,eq];rfl

end RCompress.Brotli.Encode.Packed
