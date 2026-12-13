import RCompress.Formats.Zstd.Dict.DictEmit

namespace RCompress.Zstd.Dict.Echo
open Wire LZ

def context (id distance : Nat) (data : Bytes) : Content := ⟨id,⟨1,distance,8⟩,data⟩
def request (n : Nat) := Sequence.mk 0 1 n
def code (n : Nat) : Program := ⟨[],[request n]⟩
def target (data : Bytes) (distance n : Nat) := LZ.periodic data distance n

variable {n id distance : Nat} {data bs : Bytes}

theorem valid (lo : 3 ≤ n) (hi : n ≤ 131072) : Seq.Defaultable (request n) :=
  ⟨⟨Nat.zero_le _,lo,Nat.le_trans hi (by decide)⟩,by change 0 < 1;decide,
    by change 1 < 2^29;decide⟩

theorem echo (pos : 0 < distance) (inRange : distance ≤ data.length)
    (lo : 3 ≤ n) (hi : n ≤ 131072) (id : Nat) (r : WindowRule) :
    (code n).run (context id distance data) r (target data distance n) := by
  have len : (target data distance n).length = n := by simp [target,periodic]
  have fit : (Context.mk 131072 data r).allowed 0 distance := by
    cases r <;> simp [Context.allowed,Nat.not_le_of_gt pos]
  have copy : Copy (data++[]++[]) distance (target data distance n) := by
    rw [List.append_nil,List.append_nil];exact periodic_spec pos inRange
  have rep : Transition (context id distance data).repeats 0 1 ⟨distance,1,8⟩ :=
    resolve_iff.mp rfl
  refine ⟨by rwa [len],⟨distance,1,8⟩,?_⟩
  have run := Executes.next (q := request n) (lits := []) (pool := []) (qs := [])
    (h := []) (c := ⟨131072,data,r⟩) (valid lo hi).1 rfl rep fit len copy (Executes.last ..)
  simpa only [List.append_nil,List.nil_append,context,code] using run

def extra (n : Nat) := (Band.selected Seq.matchBands n).width

theorem extraCap (lo : 3 ≤ n) (hi : n ≤ 131072) : extra n ≤ 16 := by
  have full : ∀ x ∈ Seq.matchBands, x.width ≤ 16 := by decide +kernel
  obtain ⟨b,hit,_⟩ := Band.locate Seq.match_valid lo (by omega)
  rw [extra,Band.selected_at hit]
  exact full _ (List.mem_of_getElem? hit)

def price (n : Nat) := (17+extra n)/8+1

theorem fee (got : Seq.encodePayload Seq.defaults [request n] = some bs) :
    bs.length = price n := by
  rw [Seq.encodePayload] at got
  obtain ⟨⟨s,a⟩,enc,last⟩ := Option.bind_eq_some_iff.mp got
  cases last
  rw [Seq.encodeChain] at enc;split at enc
  next =>
    simp only [↓reduceIte] at enc
    obtain ⟨⟨_,_⟩,_,endAt⟩ := Option.bind_eq_some_iff.mp enc
    cases endAt
    have zero : (Band.tailBits Seq.litBands 0).length = 0 := by decide +kernel
    have init : ∀ s, (Seq.initBits Seq.defaults s).length = 17 := by
      intro s;rw [Seq.initBits,List.length_append,List.length_append,high_length,high_length,high_length];rfl
    rw [Reverse.finish_size,List.length_append,init,Seq.extras,request]
    simp only [List.length_append,List.length_reverse,high_length,zero,
      show Nat.log2 1 = 0 by decide,Nat.zero_add,Nat.add_zero]
    rw [Band.tailBits,low_length];rfl
  next => contradiction

theorem ready (lo : 3 ≤ n) (hi : n ≤ 131072) :
    ∃ bs, payload standard.tables .store (code n) = some bs ∧ bs.length = 3+price n := by
  obtain ⟨data,found,_⟩ := Seq.default_roundtrip (qs := [request n]) (by simp)
    (fun q mem => by rw [List.mem_singleton.mp mem];exact valid lo hi)
  have len := fee found
  have bound := extraCap lo hi
  let sectionBytes := Seq.writeAmount 1 ++ [252] ++ data
  have size : (Literals.store [] ++ sectionBytes).length = 3+price n := by
    simp only [sectionBytes,List.length_append,show (Seq.writeAmount 1).length = 1 by decide +kernel,
      show (Literals.store []).length = 1 by decide +kernel,List.length_singleton,len]
    omega
  have fit : (Literals.store [] ++ sectionBytes).length ≤ 131072 := by rw [size];unfold price;omega
  have sec : repeatSection Seq.defaults [request n] = some sectionBytes := by
    simp [repeatSection,found,sectionBytes]
  refine ⟨_,?_,size⟩
  simp only [payload,code,pool,standard_tables,Option.bind_eq_bind,Option.bind_some,sec,fit,↓reduceIte]

end RCompress.Zstd.Dict.Echo
