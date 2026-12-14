import RCompress.Formats.Brotli.ModeStream

namespace RCompress.Brotli.Bridge
open Wire Resize

/-- The source-side grammar. This tests the active alphabets of
    the input's own coding headers, independently of any target. -/
def Convertible (t : ContextTables) (d : Sources) (shared : Bool) (xs out : Bytes) :=
  ∃ w a b h, (window shared).accepts w a ∧
    Portable (environment t d w) a.length {} h b ∧
    out = h.bytes.toList ∧ unpack xs = align (a++b)

variable {t : ContextTables} {d : Sources} {shared : Bool} {k : Nat}
  {file out : Bytes} {p : Image} {w : Window}

theorem Convertible.erase (yes : Convertible t d shared file out) :
    Stream t d shared file out := by
  obtain ⟨w,a,b,h,win,spec,rfl,eq⟩ := yes
  obtain ⟨_,_,run,rfl⟩ := portable_iff.mp spec
  exact ⟨_,_,_,_,win,run.erase _,rfl,eq⟩

theorem ordinary_iff : Convertible t d false file out ↔ Stream t d false file out := by
  refine ⟨Convertible.erase,?_⟩
  rintro ⟨w,a,b,h,win,run,rfl,eq⟩
  have ok := (window_valid (Grammar.run_append _ win [])).2
  have flag : w.large = false := by
    cases passed : w.large <;> simp [passed] at ok ⊢
  exact ⟨_,_,_,_,win,Portable.normal run flag,rfl,eq⟩

theorem Image.Valid.convertible (ok : p.Valid t d shared k file) :
    Convertible t d shared file p.history.bytes.toList := by
  obtain ⟨win,_,_,run,_,rfl⟩ := ok
  exact ⟨_,_,_,_,Resize.header win,portable_iff.mpr ⟨_,_,run,rfl⟩,rfl,unpack_pack _⟩

theorem Image.Valid.decoded (ok : p.Valid t d shared k file) :
    decode t d shared k file = some p.history.bytes.toList :=
  decode_iff.mpr ⟨by simpa using ok.2.1,ok.convertible.erase⟩

theorem profile_iff :
    (∃ p, parse t d shared k file = some p ∧ out = p.history.bytes.toList) ↔
    out.length ≤ k ∧ Convertible t d shared file out := by
  constructor
  · rintro ⟨p,read,rfl⟩
    have yes := parse_sound read
    exact ⟨by simpa using yes.2.1,yes.convertible⟩
  · rintro ⟨size,w,a,b,h,win,run,rfl,eq⟩
    have read := Grammar.run_append _ win []
    have valid := window_valid read
    have spelling := original read
    rw [List.append_nil,List.append_nil] at spelling
    subst a
    obtain ⟨rs,ss,program,rfl⟩ := portable_iff.mp run
    refine ⟨⟨w,rs,h,bound ss⟩,parse_complete ⟨valid,by simpa using size,ss,program,rfl,?_⟩,rfl⟩
    apply unpack_injective
    rw [serialize,unpack_pack]
    exact eq

theorem all_ordinary (t : ContextTables) (d : Sources) (k : Nat) (file : Bytes) :
    (parse t d false k file).map (fun p => p.history.bytes.toList) = decode t d false k file := by
  apply Option.ext
  intro ys
  rw [Option.map_eq_some_iff,decode_iff,← ordinary_iff,← profile_iff]
  simp only [eq_comm (b := ys)]

end RCompress.Brotli.Bridge
