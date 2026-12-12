import RCompress.Algorithms.BrotliTile

namespace RCompress.Brotli.Uniform.Tile
open Wire

variable {t : Tile} {n k : Nat}

def ref (t : Tile) (e : Environment) (x y : UInt8) : Reference :=
  ⟨16,1,t.j,contextID e.context 0 x y⟩

def code (t : Tile) (b : UInt8) := books true b t.cmd 16

theorem direct_book (b : UInt8) (t : Tile) :
    (t.code b).distance 0 t.cmd.copy = some (.single 16) := by
  have small : min 3 (t.j-2) < 4 := by omega
  simp [code,cmd,books,three,Coding.distance,small]

theorem direct_ref (t : Tile) (e : Environment) (b x y : UInt8) (xs : Bytes) (r : Recent) :
    (reference e.context (t.code b) {} r t.cmd ⟨{},x,y,xs⟩).run [] =
      some ((t.ref e x y,{}),[]) := by
  have dst : ((t.code b).params.distance r 16).run [] = some (1,[]) := by rfl
  have req : ({} : Category).request.run [] = some ({},[]) := rfl
  have imp : t.cmd.implicitDistance = false := rfl
  have mode : (t.code b).modes[0]? = some 0 := rfl
  simp only [reference,imp,Bool.false_eq_true,↓reduceIte,Grammar.run_bind,req,
    Option.bind_some,direct_book,Grammar.requireSome,
    Code.symbol,Grammar.run_pure,dst,mode]
  rfl

theorem plan_copy (ok : t.Valid) (b : UInt8) (e : Environment) (h : History)
    (n : Nat) (more : t.i < n) :
    ∃ x y, (plan e (t.code b) {} h n).accepts
      ⟨List.replicate t.i b,some (t.ref e x y),{}⟩ [] := by
  obtain ⟨x,y,lit⟩ := literal_read true b t.cmd 16 e.context (h.prior 1) (h.prior 2) [] t.i []
  refine ⟨x,y,accept_of_run ?_⟩
  have read := command_read true b 16 (cmd_valid ok) []
  rw [silent ok,List.nil_append] at read
  change (command (t.code b) {}).run [] = _ at read
  change (literals _ (t.code b) _ _ _ _ _).run [] = _ at lit
  simp only [plan,instruction,Grammar.run_bind,read,Option.bind_some,
    show t.cmd.insert = t.i from rfl,gt_iff_lt,Nat.not_lt_of_ge (Nat.le_of_lt more),
    ↓reduceIte,lit,Nat.ne_of_lt more,direct_ref,Grammar.run_pure]
  rfl

/-- A just-inserted run supplies its own seed, for every preceding history. -/
theorem copy_seed (xs : Bytes) (b : UInt8) {i : Nat} (pos : 0 < i) (j : Nat) :
    LZ.Copy (xs ++ List.replicate i b) 1 (List.replicate j b) := by
  refine ⟨by decide,by simp;omega,?_⟩
  intro a lt
  rw [List.length_replicate] at lt
  rw [List.getElem?_replicate,ite_eq_left lt,List.length_append,List.length_replicate,
    List.append_assoc,List.replicate_append_replicate,
    List.getElem?_append_right (by omega),List.getElem?_replicate,ite_eq_left (by omega)]

def update (t : Tile) (h : History) (b : UInt8) : History :=
  { h.put (List.replicate t.span b) with recent := h.recent.record 16 1 }

theorem applies (ok : t.Valid) (b : UInt8) (h : History) (e : Environment)
    (room : 1 ≤ e.window) (x y : UInt8) :
    Applies e h ⟨List.replicate t.i b,some (t.ref e x y),{}⟩ (t.update h b) := by
  have bound : 1 ≤ (h.put (List.replicate t.i b)).available e.window := by
    simp [History.available,History.put]
    have := ok.1
    omega
  have seed := copy_seed h.bytes.toList b ok.1 t.j
  rw [← History.put_list] at seed
  exact CopySpec.localCopy bound seed List.length_replicate
    (buf := (h.put (List.replicate t.span b)).bytes)
    (by simp only [History.put_list,span,List.append_assoc,List.replicate_append_replicate])

theorem execute (ok : t.Valid) (cov : t.Covers n k) (b : UInt8) (e : Environment)
    (room : 1 ≤ e.window) (h : History) :
    ∃ finalState, Body e (t.code b) {} h n finalState [] ∧
      finalState.bytes.toList = h.bytes.toList ++ List.replicate n b := by
  induction cov generalizing h with
  | empty => exact ⟨_,.endBlock rfl,by simp⟩
  | finalInsert =>
    have last := last_insert true b 16 (n := t.i) rfl ok.1 (cmd_valid ok) e h
    rw [silent ok] at last
    exact ⟨_,last,History.put_list ..⟩
  | @step n k _ ih =>
    have pos := ok.2.2.1
    have more : t.i < n+t.span := by unfold span;omega
    obtain ⟨x,y,planOk⟩ := plan_copy ok b e h _ more
    obtain ⟨result,rest,out⟩ := ih (t.update h b)
    have size : (t.update h b).bytes.size = h.bytes.size + t.span := by
      simp [update,History.put]
    have count : n+t.span-((t.update h b).bytes.size-h.bytes.size) = n := by omega
    refine ⟨result,.command (by omega) planOk (show 0 < t.j by omega)
      (applies ok b h e room x y) (by omega) (by rw [count]; exact rest),?_⟩
    rw [out]
    change (h.put (List.replicate t.span b)).bytes.toList ++ _ = _
    rw [History.put_list,List.append_assoc,List.replicate_append_replicate,Nat.add_comm]

def emit (t : Tile) (b : UInt8) (n : Nat) := write true b n t.cmd 16 []

theorem emit_spec (ok : t.Valid) (fit : t.fits n = true) (ctx : ContextTables)
    (src : Sources) (b : UInt8) (lo : 0 < n) (hi : n ≤ 16777216) :
    Stream ctx src false (t.emit b n) (List.replicate n b) := by
  have cover := (covers_iff ok (k := t.count n)).mpr ⟨fit,rfl⟩
  obtain ⟨out,body,eq⟩ := execute ok cover b (environment ctx src ⟨16,false⟩) (by change 1 ≤ 65520;decide) {}
  exact write_spec true lo hi (cmd_valid ok) (by decide : 16 < distanceSize true) body eq.symm

theorem emit_size (t : Tile) (b : UInt8) (n : Nat) :
    (t.emit b n).length = if n ≤ 65536 then 9 else 10 := by
  rw [emit,write_size,extra]
  split <;> first | rfl | split <;> rfl

end RCompress.Brotli.Uniform.Tile
