import RCompress.Formats.Container.Profiles.ArchiveDiagnostic

namespace RCompress.Container.Profiles
open RCompress.Container.Stream

variable {p : Policy} {s : Brotli.Standard} {k cap : Nat} {parts : List Bytes}
  {q : Verdict} {res : Archive × Nat}

theorem nonempty (hit : readAll p s k cap parts = some (q,res)) : q ≠ .neither := by
  rw [readAll,samePackets,Sink.packet_eq] at hit
  obtain ⟨f,_,done⟩ := Option.bind_eq_some_iff.mp hit
  split at done
  next =>
    rw [single,finish] at done
    split at done
    next => contradiction
    next possible =>
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp done
      exact (Prod.mk.inj eq).1 ▸ possible
  next => contradiction

theorem allIff :
    (∃ q, readAll p s k cap parts = some (q,res)) ↔
      ∃ prof, Extraction.decode (under p prof) s k cap parts = some res := by
  constructor
  · rintro ⟨v,hit⟩
    have active := nonempty hit
    cases v with
    | neither => contradiction
    | accepts mode need =>
      refine ⟨⟨mode,true⟩,?_⟩
      rw [← profileEq,hit]
      simp [select,Verdict.allows]
  · rintro ⟨prof,yes⟩
    rw [← profileEq,select] at yes
    obtain ⟨⟨v,z⟩,hit,ok⟩ := Option.bind_eq_some_iff.mp yes
    dsimp only at ok
    split at ok
    next => cases ok;exact ⟨_,hit⟩
    next => contradiction

theorem prescription (hit : readAll p s k cap parts = some (q,res)) (prof : Profile) :
    q.allows prof ↔ Extraction.decode (under p prof) s k cap parts = some res := by
  rw [← profileEq,hit]
  cases val : q.allows prof <;> simp [select,val]

end RCompress.Container.Profiles
