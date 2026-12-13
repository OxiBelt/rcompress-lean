import RCompress.Experiments.PeakBody

namespace RCompress.Brotli.Limit.Peak
open Wire

def startWindow (large : Bool) := Window.mk (if large then 25 else 16) large
def source := List.replicate 50640 (0 : UInt8)
def payload (large : Design) := Uniform.finalHeader 50640 ++ (headerBits large ++ encoded large)
def packed (large : Design) := pack ((startWindow large.large).wire ++ payload large)

theorem bytes (large : Bool) :
    (packed (widest large)).length = if large then 369861 else 284100 := by
  rw [packed,pack_length,payload,List.length_append,List.length_append,List.length_append,
    bodySize,headerSize,show (Uniform.finalHeader 50640).length = 20 from rfl]
  cases large <;> decide +kernel

theorem block (e : Environment) (flag : Design) (same : e.large = flag.large) (room : 0 < e.window) (pos : Nat) :
    ∃ h, MetaBlock e pos {} true h (payload flag) ∧ h.bytes.toList = source := by
  obtain ⟨h,done,out⟩ := body_ok reaches covered flag e room {}
  have len : 3*schedule.length = 50640 := by
    simp only [schedule,List.length_append,List.length_replicate]
  rw [len,body_eq] at done
  rw [len] at out
  have last := Uniform.final_ok (by decide : 0 < 50640) (by decide)
  have ok := describesHeader flag
  rw [← same] at ok
  exact ⟨h,.block last (.commands ⟨_,_,_,_,ok,done,rfl⟩),out⟩

theorem valid (ctx : ContextTables) (src : Sources) (flag : Design) :
    Stream ctx src flag.large (packed flag) source := by
  let w := startWindow flag.large
  have ok : w.Valid flag.large := by unfold w startWindow;cases flag.large <;> simp [Window.Valid]
  have width : 0 < w.size := by unfold w startWindow;cases flag.large <;> decide
  have wRead := window_read ok []
  rw [List.append_nil] at wRead
  obtain ⟨_,metaBlock,eq⟩ := block (environment ctx src w) flag rfl width w.wire.length
  exact ⟨_,_,_,_,accept_of_run wRead,.last metaBlock,eq.symm,unpack_pack _⟩

theorem supported (ctx : ContextTables) (src : Sources) (flag : Design) (limit : Nat) :
    decode ctx src flag.large limit (packed flag) = some source ↔ 50640 ≤ limit := by
  rw [decode_iff,source,List.length_replicate]
  exact ⟨fun h => h.1,fun ok => ⟨ok,valid ctx src flag⟩⟩

end RCompress.Brotli.Limit.Peak
