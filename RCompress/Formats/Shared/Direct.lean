import RCompress.Formats.Shared.References

/-! Zero-insert commands, valid in arbitrary incoming history. Each
    explicit distance is independent of the recent-offset cache. -/
namespace RCompress.Shared.Split
open Wire Brotli Uniform Shared.One

def entry (d len : Nat) := tailOf (q len) ++ payload d

def link (e : Environment) (h : History) (d len : Nat) : Reference :=
  ⟨tag d,d,len,contextID e.context 0 (h.prior 1) (h.prior 2)⟩

variable {d len n : Nat} {h next finalState : History} {e : Environment} {later : Bits}

theorem direct (e : Environment) (h : History) (pos : 0 < d) (ok : p.allowed (tag d)) :
    (reference e.context (code d len) {} h.recent (q len) ⟨{},h.prior 1,h.prior 2,[]⟩).run
      (payload d) = some ((link e h d len,{}),[]) := by
  have get := p.inverse_read h.recent pos ok []
  simp only [List.append_nil] at get
  change ((code d len).params.distance h.recent (tag d)).run (payload d) = _ at get
  have req : ({} : Category).request.run (payload d) = some ({},payload d) := rfl
  have mode : (code d len).modes[0]? = some 0 := rfl
  simp only [reference,show (q len).implicitDistance = false from rfl,
    Bool.false_eq_true,↓reduceIte,Grammar.run_bind,req,Option.bind_some,
    show (q len).copy = len from rfl,distance_book,Grammar.requireSome,
    Code.symbol,Grammar.run_pure,get,mode]
  rfl

theorem read_entry (e : Environment) (h : History) (pos : 0 < d)
    (ok : p.allowed (tag d)) (nPos : 0 < n) (legal : (q len).Valid) :
    (plan e (code d len) {} h n).accepts ⟨[],some (link e h d len),{}⟩ (entry d len) := by
  apply accept_of_run
  have cmd := command_read false 0 (tag d) legal (payload d)
  change (command (code d len) {}).run _ = _ at cmd
  have ins : (literals e.context (code d len) {} (h.prior 1) (h.prior 2) []
      (q len).insert).run (payload d) = some (⟨{},h.prior 1,h.prior 2,[]⟩,payload d) := rfl
  simp only [entry,plan,instruction,Grammar.run_bind,cmd,Option.bind_some,
    show ¬(q len).insert > n by simp [q],show (q len).insert ≠ n from (Nat.ne_of_gt nPos).symm,
    ↓reduceIte,ins,direct e h pos ok,Grammar.run_pure]

structure Step (e : Environment) (h : History) (d len : Nat) (out : History) : Prop where
  pos : 0 < d
  cap : d ≤ 67108860
  lo : 2 ≤ len
  hi : len ≤ 16777216
  action : CopySpec e h (link e h d len) out
  size : out.bytes.size = h.bytes.size + len

theorem Step.prepend (s : Step e h d len next)
    (more : Body e (code d len) {} next n finalState later) :
    Body e (code d len) {} h (len+n) finalState (entry d len ++ later) := by
  have lo := s.lo
  have cmd := read_entry e h s.pos (ordinary s.pos s.cap) (show 0 < len+n by omega)
    (valid s.lo s.hi)
  have acts : Applies e h ⟨[],some (link e h d len),{}⟩ next := by
    change CopySpec e (h.put []) _ _
    simpa [History.put] using s.action
  refine .command (by omega) cmd (show 0 < len by omega) acts (by rw [s.size];omega) ?_
  rw [s.size,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  exact more

theorem Step.single (s : Step e h d len next) :
    Body e (code d len) {} h len next (entry d len) := by
  have z : Body e (code d len) {} next 0 next [] := .endBlock rfl
  simpa only [List.append_nil,Nat.add_zero] using s.prepend z

def seed (dict : LZ.Buffer) (d : Nat) := dictionaryHead dict d d

def seeded (dict : LZ.Buffer) (d : Nat) : History :=
  ⟨(seed dict d).toArray,({} : Recent).record (tag d) d⟩

theorem seed_size {dict : LZ.Buffer} (fits : d ≤ dict.size) : (seed dict d).length = d := by
  rw [seed,head_size _ fits,Nat.min_self]

theorem init (e : Environment) (lo : 2 ≤ d) (inside : d ≤ e.sources.lz.size)
    (cap : d ≤ 16777216) :
    Step e {} d d (seeded e.sources.lz d) := by
  refine ⟨by omega,by omega,lo,cap,?_,?_⟩
  · apply CopySpec.shared (j := d) (out := []) (by omega) inside
      (by simp [History.available,link]) (.inl (Nat.le_refl _)) (by simp [link])
    simp [seed,link]
  · simp [seeded,seed_size inside]

def grow (h : History) (d len : Nat) : History :=
  let out := LZ.periodic h.bytes.toList d len
  ⟨(h.bytes.toList ++ out).toArray,h.recent.record (tag d) d⟩

theorem follow (e : Environment) (h : History) (pos : 0 < d) (cap : d ≤ 67108860)
    (history : d ≤ h.bytes.size) (window : d ≤ e.window) (lo : 2 ≤ len)
    (hi : len ≤ 16777216) : Step e h d len (grow h d len) := by
  refine ⟨pos,cap,lo,hi,?_,?_⟩
  · apply CopySpec.localCopy (out := LZ.periodic h.bytes.toList d len)
      (show d ≤ h.available e.window from Nat.le_min.mpr ⟨window,history⟩)
      (LZ.periodic_spec pos (by simpa using history)) LZ.periodic_length
    simp
  · simp [grow]

theorem grown (dict : LZ.Buffer) (pos : 0 < d) (inside : d ≤ dict.size) (extra : Nat) :
    (grow (seeded dict d) d extra).bytes.toList = LZ.periodic dict.toList d (d+extra) := by
  rw [← spill pos inside]
  simp only [grow,seeded,seed,List.toList_toArray,chunks,dictionaryHead,
    Nat.min_self,Nat.min_eq_left (Nat.le_add_right ..),Nat.add_sub_cancel_left]

end RCompress.Shared.Split
