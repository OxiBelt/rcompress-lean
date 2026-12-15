import RCompress.Formats.Zstd.Joint.BitTariff
import RCompress.Formats.Zstd.ExactSource

namespace RCompress.Zstd.Joined
open LZ LZ.Wave LZ.Wave.Joint

structure Request where
  source : Bytes
  slots : Nat
  depth : Nat
  width : Nat
  allowance : Nat
  deriving Repr

namespace Request

def work (r : Request) : Work :=
  ⟨Group.limits,[],r.source,r.slots,r.depth,r.width,r.allowance⟩

def full (v : Bytes) (slots width : Nat) : Request :=
  ⟨v,slots,131071,width,131071⟩

def solve (r : Request) := r.work.solve machine.tariff

def charge (r : Request) (ts : List Token) : Joint.Price :=
  (BitPath.score ts,Direct.Period.cost r.width r.work.cap ts)

variable {r : Request} {x : Solution Late Unit} {ts : List Token}

theorem projection (wide : 0 < r.width) (hit : x ∈ r.solve) :
    Expands Group.limits [] x.tokens r.source ∧ x.price = r.charge x.tokens := by
  have ok := (r.work.valid machine.tariff wide).valid _ hit
  have eq := machine.projection r.work.sound wide ok
  rw [priced] at eq
  exact ⟨r.work.sound _ ok.1,eq⟩

theorem covers (wide : 0 < r.width) (all : r.work.Full)
    (source : Expands Group.limits [] ts r.source) (room : Rebase.required ts ≤ r.work.cap) :
    ∃ y ∈ r.solve, Under y.price (r.charge ts) := by
  have prog := Rebase.maximal source room
  obtain ⟨ok,len,_⟩ := Direct.optimal (Direct.live (prog.read source) wide)
  rw [← Direct.Period.result source wide] at len
  exact (r.work.full machine.tariff wide all).covers _
    ⟨ts,source,exact_price.mpr rfl,_,prog,_,ok,len⟩

theorem possible (wide : 0 < r.width) (all : r.work.Full) : r.solve ≠ [] := by
  have room (xs : Bytes) : Rebase.required (xs.map Token.lit) ≤ r.work.cap := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons _ _ ih => exact ih
  obtain ⟨x,mem,_⟩ := covers wide all (LZ.literals ..) (room _)
  intro empty;rw [empty] at mem;contradiction

theorem complete (wide : 0 < r.width) (deep : r.work.Full) {p : Joint.Price} :
    p ∈ r.solve.map Solution.price ↔ p ∈ Joint.Oracle.reference machine.tariff
      Group.limits [] r.source r.width r.work.cap := r.work.complete machine.tariff wide deep p

theorem replay (wide : 0 < r.width) (hit : x ∈ r.solve) (rule : WindowRule)
    (repeats : Repeats) (h : Bytes) (small : r.source.length ≤ 131072) :
    Executes (Group.ctx rule) repeats h (Group.pool x.tokens) (Group.groups 0 x.tokens)
        r.source (Group.endpoint repeats (Group.groups 0 x.tokens)) ∧
    x.run r.width r.work.cap [] = some r.source := by
  have prior := (projection wide hit).1.older h
  have run := Group.gather rule repeats (a := []) prior (by simpa)
  exact ⟨run,(r.work.replay machine.tariff wide hit).1⟩

end Request
end RCompress.Zstd.Joined

namespace RCompress.Zstd.Joined.Request
open LZ LZ.Wave LZ.Wave.Joint

theorem bit_minimum (v : Bytes) (slots w : Nat) (wide : 0 < w) (small : v.length ≤ 131072) :
    ((full v slots w).solve.map (fun x => x.price.1)).min? =
      some (BitPath.score ((BitPath.full slots).tokens v)) := by
  let r := full v slots w
  have deep : r.work.Full := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have enough : 0 < r.width := wide
  have legal := (BitPath.full slots).valid v
  have rule : Rebase.required ((BitPath.full slots).tokens v) ≤ r.work.cap :=
    Rebase.window legal
  obtain ⟨x,hit,low⟩ := covers (r := r) enough deep legal rule
  have best (z : Solution Late Unit) (mem : z ∈ r.solve) :
      BitPath.score ((BitPath.full slots).tokens v) ≤ z.price.1 := by
    have ⟨valid,eq⟩ := projection enough mem
    rw [eq,BitPath.exact_min slots small]
    exact LZ.best_min _ valid
  rw [List.min?_eq_some_iff]
  refine ⟨List.mem_map.mpr ⟨_,hit,Nat.le_antisymm low.1 (best _ hit)⟩,?_⟩
  intro q found
  obtain ⟨y,mem,rfl⟩ := List.mem_map.mp found
  exact best y mem

end RCompress.Zstd.Joined.Request
