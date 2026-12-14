import RCompress.Formats.Deflate.AliasConvert

namespace RCompress.Deflate.Variant.Repair
open Wire LZ

variable {rule : Dynamic.Rule} {w pos k : Nat} {h out xs tail : Bytes} {bits : Bits} {last : Bool}

theorem former (ok : Block rule w pos h last out bits) :
    ∃ r p, Section rule pos last r bits ∧ Expands (Fused.policy w) h r.atoms out ∧
      p ∈ options r ∧ p.span pos = bits.length := by
  cases ok with
  | stored raw =>
    refine ⟨_,.stored [] out,.stored raw,literals ..,by simp [options,offer],?_⟩
    cases raw with
    | block gap len check _ =>
      have := len.1
      have := check.1
      simp only [Splice.Piece.span,List.length_cons,List.length_append,unpack_length]
      omega
  | fixed compressed =>
    obtain ⟨ts,body,expanded⟩ := compressed
    refine ⟨.fixed ts,fixedFor (.fixed ts),.fixed (Events.strict body),expanded,
      List.mem_cons_self ..,?_⟩
    obtain ⟨_,rfl⟩ := body_encoding.mp body
    simp [fixedFor,Record.atoms,Splice.Piece.span]
  | @dynamic books head tsBits valid compressed =>
    obtain ⟨ts,old,expanded⟩ := compressed
    obtain ⟨ready,eq⟩ := body_encoding.mp old
    have accept := (possible (Events.strict old)).mp ready
    refine ⟨.coded books head ts,.dynamic (head++tsBits),.coded valid (Events.strict old),
      expanded,?_,by simp [Splice.Piece.span]⟩
    simp [options,offer,accept,eq]

theorem old_path (ok : StreamBits rule w pos h out bits) :
    ∃ rs ps, Script rule pos rs bits ∧ Expands (Fused.policy w) h (atoms rs) out ∧
      From rs ps ∧ finish pos ps = pos+bits.length := by
  induction ok with
  | last b =>
    obtain ⟨r,p,record,live,inMenu,price⟩ := former b
    exact ⟨_,_,.last record,by rwa [one],.step inMenu .nil,
      by rw [advance,price];rfl⟩
  | cons b _ ih =>
    obtain ⟨r,p,record,live,inMenu,price⟩ := former b
    obtain ⟨rs,ps,wire,more,chosen,bill⟩ := ih
    exact ⟨_,_,.more record wire,expands_append.mpr ⟨_,_,live,more,rfl⟩,.step inMenu chosen,
      by rw [advance,price,bill,List.length_append,Nat.add_assoc]⟩

theorem nonexpanding {raw : Bytes} (original : readStream rule w h k (xs++tail) = some (out,tail))
    (changed : convert rule k (xs++tail) = some (raw,tail)) : raw.length ≤ xs.length := by
  obtain ⟨size,front,⟨bs,pad,script,short,eq⟩,same⟩ := stream_iff.mp original
  have fixed : xs = front := List.append_cancel_right same
  subst front
  obtain ⟨rs,ps,trace,exec,valid,price⟩ := old_path script
  have ready : Program rule rs xs := ⟨_,_,trace,short,eq⟩
  have hit := (collect_iff (tail := tail)).mpr ⟨Nat.le_trans exec.progress size,_,ready,rfl⟩
  rw [convert,hit] at changed
  cases changed
  have cap := congrArg List.length eq
  rw [unpack_length,List.length_append] at cap
  unfold finish at price
  apply Nat.le_trans (minimum valid)
  rw [write,pack_length];omega

end RCompress.Deflate.Variant.Repair
