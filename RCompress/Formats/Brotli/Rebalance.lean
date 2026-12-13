import RCompress.Cost.RunPenalty

namespace RCompress.Brotli.Run.Aux
open Wire

structure Description where
  bits : Bits
  commands : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def recode (scale fee : Nat) (bs : List Piece) (o : Offer) : Option Description := do
  let c ← buildCL o.skip o.es
  let ops ← spell (adjust scale fee (quote c o.ds)) bs
  return ⟨witness o.skip o.es c ops,ops.length⟩

variable {o : Offer} {limit : Nat} {ws : List Nat} {c : Code}

theorem source (ok : Input limit ws) (valid : Quoted (pieces 8 ws) o c) :
    ∃ ops t, Supported c ops ∧ Expands {} ops ws t ∧
      2+(fields o.es).length+(encode c ops).length = o.price ∧
      ∀ other u, Supported c other → Expands {} other ws u →
        (encode c ops).length ≤ (encode c other).length := by
  obtain ⟨_,_,_,active,n,fee,cost⟩ := valid
  rw [total_bill (pieces_good 8 ws ok.bound)] at fee
  obtain ⟨ops,hit,rfl⟩ := Option.map_eq_some_iff.mp fee
  have base := solve (quote c o.ds) {} ws (by decide) ok.bound (starts ws)
  obtain ⟨provided,t,run⟩ := base.sound _ hit
  have on := (availability active).mp provided
  refine ⟨ops,t,on,run,by rw [charged active provided,cost],?_⟩
  intro other u allowed done
  have enabled := (availability active).mpr allowed
  obtain ⟨_,found,cheap⟩ := base.cover _ _ enabled done
  rw [hit] at found
  cases found
  rwa [charged active provided,charged active enabled]

def Score (scale fee : Nat) (x : Description) := (scale+1)*x.bits.length + fee*x.commands

theorem recoded (scale fee : Nat) (ok : Input limit ws) (valid : Quoted (pieces 8 ws) o c) :
    ∃ x, recode scale fee (pieces 8 ws) o = some x ∧ (prefixCode limit).accepts (book ok) x.bits ∧
      x.commands ≤ ws.length ∧ o.price ≤ x.bits.length ∧
      ∀ ops t, Supported c ops → Expands {} ops ws t →
        Score scale fee x ≤ (scale+1)*(witness o.skip o.es c ops).length + fee*ops.length := by
  obtain ⟨other,u,on,run,size,cheap⟩ := source ok valid
  obtain ⟨mode,built,read,active,_⟩ := valid
  obtain ⟨out,t,hit,supported,body,_⟩ := weighted scale fee ok.bound active on run
  refine ⟨⟨witness o.skip o.es c out,out.length⟩,?_,transmit (o := o) ok mode read supported body,command_cap body,?_,?_⟩
  · simp [recode,built,hit,witness]
  · dsimp only
    rw [witness,List.length_append,List.length_append,low_length,← size]
    exact Nat.add_le_add_left (cheap _ _ supported body) _
  · intro ops final allowed done
    obtain ⟨_,_,found,_,_,le⟩ := weighted scale fee ok.bound active allowed done
    rw [hit] at found
    cases found
    simp only [Score,witness,List.length_append,low_length,Nat.mul_add,Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.add_le_add_left le _) _

theorem same_size (ok : Input limit ws) (valid : Quoted (pieces 8 ws) o c) :
    ∃ x, recode ws.length 1 (pieces 8 ws) o = some x ∧
      (prefixCode limit).accepts (book ok) x.bits ∧ x.bits.length = o.price ∧
      ∀ ops t, Supported c ops → Expands {} ops ws t →
        (witness o.skip o.es c ops).length = o.price → x.commands ≤ ops.length := by
  obtain ⟨x,hit,accepted,_,low,optimal⟩ := recoded ws.length 1 ok valid
  have best (ops : List Op) t (on : Supported c ops) (run : Expands {} ops ws t)
      (size : (witness o.skip o.es c ops).length = o.price) :
      x.bits.length = o.price ∧ x.commands ≤ ops.length := by
    have le := optimal _ _ on run
    rw [Score,size,Nat.one_mul,Nat.one_mul] at le
    exact (lex_cost (command_cap run) le).resolve_left (Nat.not_lt_of_ge low)
  obtain ⟨ops,t,on,run,size,_⟩ := source ok valid
  exact ⟨x,hit,accepted,(best ops t on run
    (by rw [witness,List.length_append,List.length_append,low_length,size])).1,
    fun _ _ a b s => (best _ _ a b s).2⟩

end RCompress.Brotli.Run.Aux
