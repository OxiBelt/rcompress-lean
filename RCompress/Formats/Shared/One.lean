import RCompress.Formats.Shared.Stream
import RCompress.Formats.Brotli.Fill
import RCompress.Algorithms.Periodic

namespace RCompress.Shared.One
open Wire Brotli Uniform

def p : Distances := ⟨0,0,false⟩
def tag (d : Nat) := (p.inverse d).1
def payload (d : Nat) := low (p.bits (tag d)) (p.inverse d).2

def q (len : Nat) : Command := ⟨0,len,false⟩
def code (d len : Nat) := books false 0 (q len) (tag d)
def ref (d len : Nat) : Reference := ⟨tag d,d,len,0⟩

def emit (n d len : Nat) := write false 0 n (q len) (tag d) (tailOf (q len) ++ payload d)

variable {d n len : Nat}

theorem ordinary (pos : 0 < d) (lim : d ≤ 67108860) : p.allowed (tag d) := by
  have low : 4 ≤ d-1+4 := by omega
  have bound : (d-1+4).log2 < 26 :=
    (Nat.log2_lt (by omega : d-1+4 ≠ 0)).mpr (by omega)
  obtain ⟨_,_,top⟩ := Distances.high_bounds low
  refine ⟨?_,.inl rfl⟩
  change tag d < 64
  simp only [tag,p,Distances.inverse,show ¬d ≤ 0 by omega,↓reduceIte,Distances.scale,Distances.afterDirect,
    Nat.sub_zero,Nat.pow_zero,Nat.div_one,Nat.mod_one,Nat.zero_add,Nat.one_mul]
  omega

theorem valid (lo : 2 ≤ len) (hi : len ≤ 16777216) : (q len).Valid := by
  simp [q,Command.Valid];omega

theorem distance_book (d len : Nat) : (code d len).distance 0 len = some (.single (tag d)) := by
  have short : min 3 (len-2) < 4 := by omega
  simp [code,Coding.distance,books,three,short]

theorem read_reference (t : ContextTables) (pos : 0 < d) (ok : p.allowed (tag d)) :
    (reference t (code d len) {} {} (q len) ⟨{},0,0,[]⟩).run (payload d) =
      some ((ref d len,{}),[]) := by
  have get := p.inverse_read {} pos ok []
  simp only [List.append_nil] at get
  change ((code d len).params.distance {} (tag d)).run (payload d) = _ at get
  have req : ({} : Category).request.run (payload d) = some ({},payload d) := rfl
  have imp : (q len).implicitDistance = false := rfl
  have mode : (code d len).modes[0]? = some 0 := rfl
  simp only [reference,imp,Bool.false_eq_true,↓reduceIte,Grammar.run_bind,req,
    Option.bind_some,show (q len).copy = len from rfl,distance_book,Grammar.requireSome,
    Code.symbol,Grammar.run_pure,get,mode]
  rfl

theorem read_plan (e : Environment) (pos : 0 < d) (ok : p.allowed (tag d)) (out : 0 < n)
    (legal : (q len).Valid) :
    (plan e (code d len) {} {} n).accepts ⟨[],some (ref d len),{}⟩
      (tailOf (q len) ++ payload d) := by
  apply accept_of_run
  have cmd := command_read false 0 (tag d) legal (payload d)
  change (command (code d len) {}).run _ = _ at cmd
  have ins : (literals e.context (code d len) {} (History.prior {} 1)
      (History.prior {} 2) [] (q len).insert).run (payload d) =
      some (⟨{},0,0,[]⟩,payload d) := rfl
  simp only [plan,instruction,Grammar.run_bind,cmd,Option.bind_some,
    show ¬(q len).insert > n by simp [q],show (q len).insert ≠ n from (Nat.ne_of_gt out).symm,
    ↓reduceIte,ins,read_reference e.context pos ok,Grammar.run_pure]

theorem spec (ctx : ContextTables) (sources : Sources) {result : History}
    (pos : 0 < d) (ok : p.allowed (tag d)) (out : 0 < n) (fit : n ≤ 16777216)
    (legal : (q len).Valid)
    (action : CopySpec (environment ctx sources ⟨16,false⟩) {} (ref d len) result)
    (size : result.bytes.size = n) :
    Stream ctx sources true (emit n d len) result.bytes.toList := by
  let e := environment ctx sources ⟨16,false⟩
  have start : (window true).accepts ⟨16,false⟩ [false] := accept_of_run rfl
  have header := triple_read false 0 legal (show tag d < distanceSize false from ok.1)
  have endState : Body e (code d len) {} result (n-(result.bytes.size-(History.mk #[] {}).bytes.size))
      result [] := by
    change Body _ _ _ _ (n-(result.bytes.size-0)) _ _
    rw [size,Nat.sub_zero,Nat.sub_self]
    exact .endBlock rfl
  have planOk := read_plan e pos ok out legal
  have body := Body.command out planOk (show 0 < len from Nat.lt_of_lt_of_le (by decide) legal.2.1)
    action (by simp [size]) endState
  rw [List.append_nil] at body
  exact ⟨_,_,_,_,start,.last (.block (final_ok out fit)
    (.commands ⟨_,_,_,_,header,body,rfl⟩)),rfl,unpack_pack _⟩

end RCompress.Shared.One
