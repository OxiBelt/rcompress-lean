import RCompress.Cost.AliasFull

namespace RCompress.Deflate.Variant.Dual
open LZ Wire RCompress.Deflate.Dynamic

variable {ts : List Token} {f : Bool} {b : Books} {head bits data x y : Bits}
  {w k : Nat} {h out tail suffix : Bytes}

theorem separate {c : Books} {head' data' : Bits} {us : List Token}
    (first : HeaderSpec .complete b head) (lhs : Events b.ll b.dd ts data)
    (last : HeaderSpec .complete c head') (rhs : BodySpec c.ll c.dd us data')
    (eq : head++data++x = head'++data'++y) : BodySpec b.ll b.dd ts data := by
  rw [List.append_assoc,List.append_assoc] at eq
  have a := (header_iff (bs := head++(data++x)) (rest := data++x)).mpr ⟨_,first,rfl⟩
  have d := (header_iff (bs := head'++(data'++y)) (rest := data'++y)).mpr ⟨_,last,rfl⟩
  rw [eq,d] at a
  obtain ⟨rfl,join⟩ := Prod.mk.inj (Option.some.inj a)
  obtain ⟨rfl,rfl,_⟩ := unique lhs (Events.strict rhs) join.symm
  exact rhs

theorem enforced (hdr : HeaderSpec .complete b head) (src : Events b.ll b.dd ts data)
    (read : StreamBits .complete w 0 h out bits) (same : close head data++x = bits++y) :
    BodySpec b.ll b.dd ts data := by
  cases read with
  | last block =>
    cases block with
    | stored | fixed => simp [close] at same
    | dynamic fields payload =>
      obtain ⟨us,ordinary,_⟩ := payload
      simp only [close,List.cons_append,List.cons.injEq,true_and] at same
      exact separate hdr src fields ordinary same
  | cons block _ => cases block <;> simp [close] at same

theorem admitted (valid : Ready fixedLL fixedD ts)
    (hit : readStream .complete w h k (pack (trial ts f)++tail) = some (out,suffix)) :
    BodySpec (Learn.book f ts).ll (Learn.book f ts).dd ts (shortest (Learn.book f ts) ts) := by
  obtain ⟨_,front,⟨data,pad,read,_,eq⟩,join⟩ := stream_iff.mp hit
  have raw := congrArg unpack join
  rw [unpack_append,unpack_append,unpack_pack,align,eq,List.append_assoc,List.append_assoc] at raw
  exact enforced (fee ts f) (eligible valid f) read raw

theorem equalized (valid : Ready fixedLL fixedD ts)
    (bodyOk : BodySpec (Learn.book f ts).ll (Learn.book f ts).dd ts
      (shortest (Learn.book f ts) ts)) :
    trial ts f = original ts := by
  have same : Learn.book f ts = Training.train ts := by
    cases f with
    | false => rw [Learn.book,Learn.identity]
    | true =>
      have empty : Variant.ordinary (Learn.book true ts) = 0 := by
        have le : (Learn.book true ts).literals.length ≤ 285 := by
          rw [Learn.book,(Training.sizes _).1,Learn.restrict valid]
          exact Nat.min_le_left ..
        rw [Variant.ordinary,PrefixCode.width,List.getElem?_eq_none le]
        rfl
      have allowed := (Repair.possible (eligible valid true)).mp (body_encoding.mp bodyOk).1
      have no : count258 ts = 0 := allowed.resolve_left (by omega)
      rw [Learn.book,Learn.same no]
  rw [trial,original,(body_encoding.mp bodyOk).2,same]

theorem rejects (valid : Ready fixedLL fixedD ts) (different : switch ts = true)
    (w : Nat) (h : Bytes) (k : Nat) (tail : Bytes) :
    readStream .complete w h k (encode ts++tail) = none := by
  rw [encode,ite_eq_left different,bytes,winner]
  cases hit : readStream .complete w h k (pack (trial ts (choice ts))++tail) with
  | none => rfl
  | some pair =>
    obtain ⟨a,z⟩ := pair
    have same := equalized valid (admitted valid hit)
    rw [switch,bytes,winner,same,strict] at different
    simp at different

end RCompress.Deflate.Variant.Dual
