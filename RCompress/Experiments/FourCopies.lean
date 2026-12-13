import RCompress.Formats.Deflate.Suspend
import RCompress.Cost.PacketCap

namespace RCompress.Deflate.Streaming.Peak
open Wire LZ RCompress.Deflate.Dynamic Live

def tables : Books :=
  ⟨List.replicate 256 0 ++ [1] ++ List.replicate 28 0 ++ [1],[1],
    by decide +kernel,by decide⟩

def metaCodes : Metadata :=
  ⟨286,1,[0,0,0,1] ++ List.replicate 13 0 ++ [1],by decide +kernel⟩

def widths := tables.literals ++ tables.distances
def header := metaCodes.bits ++ directBits metaCodes.alphabet widths

theorem supported (x : Nat) (here : x ∈ widths) :
    x < 16 ∧ metaCodes.alphabet.active x ∧ (metaCodes.alphabet.word x).length = 1 := by
  have either : x = 0 ∨ x = 1 := by
    simp only [widths,tables,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      List.mem_replicate] at here
    omega
  change x < 16 ∧ 0 < PrefixCode.width (scatter metaCodes.fields) x ∧
    (PrefixCode.word .shorterFirst (scatter metaCodes.fields) x).length = 1
  rw [PrefixCode.book_size]
  rcases either with rfl|rfl <;> decide +kernel

theorem legal : HeaderSpec .complete tables header := by
  have ok : metaCodes.valid .complete := by unfold Metadata.valid;decide +kernel
  refine .trees (meta_encoding.mpr ⟨ok,rfl⟩) (by decide +kernel) rfl
    (direct_spec _ _ fun x h => ⟨(supported x h).1,(supported x h).2.1⟩) (by decide +kernel)

theorem size : header.length = 355 := by
  have all (xs : List Nat) (ok : xs ⊆ widths) :
      (directBits metaCodes.alphabet xs).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [directBits,List.flatMap_cons,List.length_append,(supported x (ok List.mem_cons_self)).2.2,
        ← directBits,ih (fun _ h => ok (List.mem_cons_of_mem _ h)),List.length_cons]
      omega
  rw [header,List.length_append,meta_size,all _ (fun _ h => h)]
  decide +kernel

def lead := fixedBlock false [.lit 65] ++ (true::false::true::header)
def preamble := pack lead

theorem lead_bits : lead.length = 376 := by
  rw [lead,List.length_append,List.length_cons,List.length_cons,List.length_cons,size]
  decide +kernel

def state := Mode.codes true (dynamic tables)

theorem entered : Goes .complete 0 .entry state (unpack preamble) [.lit 65] := by
  have start : Goes .complete 0 .entry (.codes false fixed) [false,true,false] [] :=
    .entry (e := .static false) (.fixed _)
  have path : BodySpec fixed.ll fixed.dd [.lit 65] (body fixedLL fixedD [.lit 65]) := by
    exact body_encoding.mpr ⟨fixed_ready (literals limits [] [65]),rfl⟩
  have complete := start.trans (code_fragment _ false path)
  have up : Goes .complete 0 .entry .entry (fixedBlock false [.lit 65]) [.lit 65] := complete
  have fields := tree_fragment (0+(fixedBlock false [.lit 65]).length) true legal
  rw [preamble,unpack_pack,align_already (by rw [lead_bits])]
  simpa [lead,state] using up.trans fields

def copy := Token.copy 1 258

theorem pair : ItemSpec tables.ll tables.dd (some copy) [true,false] := by
  apply item_encoding.mpr
  constructor
  · change 3 ≤ 258 ∧ 258 ≤ 258 ∧ 1 ≤ 1 ∧ 1 ≤ 32768 ∧
      0 < PrefixCode.width tables.literals (lengthSymbol 258) ∧
      0 < PrefixCode.width tables.distances (Band.find 1 offsets)
    decide +kernel
  · change [true,false] = PrefixCode.word .shorterFirst tables.literals (lengthSymbol 258) ++
      Band.tailBits lengths 258 ++ PrefixCode.word .shorterFirst tables.distances
        (Band.find 1 offsets) ++ Band.tailBits offsets 1
    decide +kernel

theorem quad (pos : Nat) :
    Goes .complete pos state state (octet 85) [copy,copy,copy,copy] := by
  have single (n : Nat) : Goes .complete n state state [true,false] [copy] :=
    hop (a := command true (dynamic tables) (some copy)) ⟨_,pair,rfl⟩
  exact (single pos).trans ((single (pos+2)).trans ((single (pos+2+2)).trans (single (pos+2+2+2))))

end RCompress.Deflate.Streaming.Peak
