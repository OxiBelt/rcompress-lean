import RCompress.Formats.Zstd.TargetMode

namespace RCompress.Zstd.Retarget

variable {p : Policy} {g : Goal} {z : Packet} {body tr out : Bytes}
  {r : RawHeader} {f : Form} {q : Request}

theorem complete (ok : source p z body tr out) (g : Goal) :
    ∃ q, inspect p g z = some q ∧ q.count = out.length ∧
      q.cap = g.cap ∧ q.dict = z.header.dictionary ∧ q.checksum = z.header.checksum := by
  obtain ⟨wire,_,semantic⟩ := ok
  cases semantic with
  | standard _ dict run _ _ =>
    obtain ⟨x,got,⟨_,_,sz,_⟩,_⟩ := Projection.source wire run
    simp only [List.length_nil] at got
    exact ⟨⟨g.demand x.need,g.cap,x.count,z.header.dictionary,z.header.checksum⟩,
      by simp [inspect,dict,got],sz,rfl,rfl,rfl⟩

theorem exact (ok : source p z body tr out) (got : inspect p g z = some q) :
    Offers q f r ↔ Supports p g z body tr out f r := by
  obtain ⟨wire,trail,semantic⟩ := ok
  cases semantic with
  | @standard _ _ _ d _ last _ dict run _ check =>
    obtain ⟨x,found,⟨_,fit,sz,_⟩,move⟩ := Projection.source wire run
    simp only [List.length_nil] at found
    simp [inspect,dict,found] at got
    subst q
    simp only [Offers,sz,Supports]
    constructor
    · rintro ⟨v,single,known,id,flag,lo,hi⟩
      have chosen : ∀ rule, g.requires rule →
          BlockStream r.meaning.window z.blocks body ∧
          FrameOutput (g.apply p rule) (z.withHeader r) out := by
        intro rule required
        let c := context (g.apply p rule) r.meaning d
        have target : x.need.fits c := ⟨fit.1,(g.exact ..).mp lo rule required⟩
        obtain ⟨syntaxOk,semanticOk⟩ := move c target rfl
        have len : lengthOK r.meaning.content out.length := by
          rw [known]; cases f <;> simp [Form.content,lengthOK]
        have choose : chooseDictionary (g.apply p rule) r.meaning.dictionary = some d :=
          by rw [id]; exact dict
        exact ⟨syntaxOk,.standard hi choose semanticOk len (by rw [flag]; exact check)⟩
      obtain ⟨rule,req⟩ := g.nonempty
      exact ⟨v,single,known,id,flag,(chosen rule req).1,by rw [flag]; exact trail,
        fun u e => (chosen u e).2⟩
    · rintro ⟨v,single,known,id,flag,wire',_,target⟩
      have available (rule : WindowRule) (req : g.requires rule) :
          x.need.floor rule ≤ r.meaning.window ∧ r.meaning.window ≤ g.cap := by
        cases target rule req with
        | @standard _ _ _ d' _ _ win dict' run' _ _ =>
          rw [id] at dict'
          change chooseDictionary p z.header.dictionary = some d' at dict'
          rw [dict,Option.some.injEq] at dict'
          subst d'
          obtain ⟨y,eq,⟨_,works,_⟩,_⟩ := Projection.source wire' run'
          simp only [List.length_nil,found,Option.some.injEq] at eq
          subst y
          exact ⟨works.2,win⟩
      obtain ⟨rule,req⟩ := g.nonempty
      exact ⟨v,single,known,id,flag,(g.exact ..).mpr fun u e => (available u e).1,
        (available rule req).2⟩

end RCompress.Zstd.Retarget
