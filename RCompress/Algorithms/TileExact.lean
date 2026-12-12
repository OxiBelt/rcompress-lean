import RCompress.Algorithms.TileReplay

namespace RCompress.Brotli

theorem Applies.unique {e h op first second}
    (a : Applies e h op first) (b : Applies e h op second) : first = second := by
  let limit := first.bytes.size + second.bytes.size
  have := a.grows
  have bound : op.literals.length ≤ limit := by unfold limit;omega
  have left : issue e h limit op = some first :=
    (issue_iff bound).mpr ⟨a,by unfold limit;omega⟩
  have right : issue e h limit op = some second :=
    (issue_iff bound).mpr ⟨b,by unfold limit;omega⟩
  exact Option.some.inj (left.symm.trans right)

namespace Uniform.Tile
open Wire

variable {t : Tile} {n : Nat} {b : UInt8} {e : Environment} {h result : History} {bits : Bits}

theorem necessary (ok : t.Valid) (room : 1 ≤ e.window)
    (spec : Body e (t.code b) {} h n result bits) : ∃ k, t.Covers n k := by
  induction n using Nat.strongRecOn generalizing h bits with
  | ind n ih =>
  cases spec with
  | endBlock => exact ⟨_,.empty⟩
  | @command _ _ n op a next _ _ _ parsed _ action limit rest =>
    by_cases small : n < t.i
    · have hit := Grammar.run_append _ parsed []
      have read := command_read true b 16 (cmd_valid ok) (a ++ [])
      rw [silent ok,List.nil_append] at read
      change (command (t.code b) {}).run _ = _ at read
      simp only [plan,instruction,Grammar.run_bind,read,Option.bind_some,
        show t.cmd.insert = t.i from rfl,gt_iff_lt,small,↓reduceIte,Grammar.run_reject] at hit
      contradiction
    by_cases same : n = t.i
    · subst n; exact ⟨_,.finalInsert⟩
    obtain ⟨x,y,copy⟩ := plan_copy ok b e h n (by omega)
    obtain ⟨rfl,_⟩ := Grammar.unique _ parsed copy (p := []) (q := a) (by simp)
    have eq := action.unique (applies ok b h e room x y)
    subst next
    have len : (t.update h b).bytes.size = h.bytes.size + t.span := by
      simp [update,History.put]
    rw [len,Nat.add_sub_cancel_left] at rest
    have : 0 < t.span := by unfold span;have := ok.1;omega
    obtain ⟨k,cov⟩ := ih (n-t.span) (by omega) rest
    exact ⟨_,by simpa only [Nat.sub_add_cancel (show t.span ≤ n by omega)] using cov.step⟩

theorem body_iff (ok : t.Valid) (room : 1 ≤ e.window) :
    (∃ res data, Body e (t.code b) {} h n res data) ↔ t.fits n = true := by
  constructor
  · rintro ⟨res,data,cmds⟩
    obtain ⟨k,hk⟩ := necessary ok room cmds
    exact ((covers_iff ok).mp hk).1
  · intro fit
    have cover := (covers_iff ok (k := t.count n)).mpr ⟨fit,rfl⟩
    obtain ⟨res,spec,_⟩ := execute ok cover b e room h
    exact ⟨res,[],spec⟩

theorem meta_prefix {last : Bool} {a r : Bits} {out : History} {pos : Nat}
    (ok : t.Valid) (lo : 0 < n) (hi : n ≤ 16777216)
    (env : e.large = false) (room : 1 ≤ e.window)
    (spec : MetaBlock e pos {} last out a)
    (pref : a ++ r = finalHeader n ++ (triple true b t.cmd 16 ++ bits)) :
    last = true ∧ t.fits n = true := by
  cases spec with
  | @block hd u _ v head pay =>
    rw [List.append_assoc] at pref
    obtain ⟨eq,tail⟩ := Grammar.unique header head (final_ok lo hi) pref
    subst hd
    refine ⟨rfl,?_⟩
    cases pay with
    | commands cmd =>
      obtain ⟨s,c,x,y,start,body,rfl⟩ := cmd
      rw [env] at start
      rw [List.append_assoc] at tail
      obtain ⟨pair,_⟩ := Grammar.unique _ start
        (triple_read true b (cmd_valid ok) (by decide : 16 < distanceSize true)) tail
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
      exact (body_iff ok room (b := b) (h := {})).mp ⟨_,_,body⟩

theorem block_prefix {a r : Bits} {out : History} {pos : Nat}
    (ok : t.Valid) (lo : 0 < n) (hi : n ≤ 16777216)
    (env : e.large = false) (room : 1 ≤ e.window)
    (spec : Sequence e pos {} out a)
    (pref : a ++ r = finalHeader n ++ (triple true b t.cmd 16 ++ bits)) :
    t.fits n = true := by
  cases spec with
  | last step => exact (meta_prefix ok lo hi env room step pref).2
  | more step _ =>
    rw [List.append_assoc] at pref
    exact (meta_prefix ok lo hi env room step pref).2

theorem stream_iff (ok : t.Valid) (lo : 0 < n) (hi : n ≤ 16777216)
    {ctx : ContextTables} {src : Sources} {out : Bytes} :
    Stream ctx src false (t.emit b n) out ↔ t.fits n = true ∧ out = List.replicate n b := by
  constructor
  · intro spec
    have actual := decode_iff.mpr ⟨Nat.le_refl out.length,spec⟩
    obtain ⟨w,a,c,h,start,seq,_,word⟩ := spec
    have standard : (window false).accepts ⟨16,false⟩ [false] := accept_of_run rfl
    rw [emit,write,unpack_pack,align,align,List.append_assoc] at word
    obtain ⟨rfl,tail⟩ := Grammar.unique _ start standard
      (q := (finalHeader n ++ (triple true b t.cmd 16 ++ [])) ++ _) word.symm
    rw [List.append_assoc,List.append_assoc,List.nil_append] at tail
    have fit := block_prefix ok lo hi rfl (show 1 ≤ 65520 by decide) seq tail
    let bound := n+out.length
    have x : decode ctx src false bound (t.emit b n) = some out := by
      exact decode_iff.mpr ⟨Nat.le_add_left .., (decode_iff.mp actual).2⟩
    have y : decode ctx src false bound (t.emit b n) = some (List.replicate n b) := by
      exact decode_iff.mpr ⟨by simp [bound],emit_spec ok fit _ _ _ lo hi⟩
    exact ⟨fit,Option.some.inj (x.symm.trans y)⟩
  · rintro ⟨fit,rfl⟩
    exact emit_spec ok fit _ _ _ lo hi

end Uniform.Tile
end RCompress.Brotli
