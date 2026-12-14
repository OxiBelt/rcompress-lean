import RCompress.Cost.PhysicalMinimum
import RCompress.Algorithms.GroupCombine

namespace RCompress.Shared.Group.Physical
open Brotli Common Real

def encodeOne (s : Standard) (dict : Bytes) (length : Nat) (x : Input) :=
  match Group.plan s true dict [x] with
  | none => 0
  | some b => Common.encode (gather length b.clients)

def joinOne (s : Standard) (dict : Bytes) (length : Nat) (state : BitVec 68) (x : Input) :=
  (Common.expand (Common.combine state (encodeOne s dict length x))).cap

theorem pair (s : Standard) {f : File} {dict : Bytes} (wire : File.WireWord true f dict)
    (x y : Input) (q : Batch) (read : Group.plan s true dict [x,y] = some q) :
    joinOne s dict f.lz.length (encodeOne s dict f.lz.length x) y =
      optimalCut f.lz.length q.clients := by
  obtain ⟨old,inputs,each⟩ := plan_iff.mp read
  have size := wire.1.1
  have cap : f.lz.length < 2^62 :=
    Nat.lt_of_le_of_lt size (by decide : maxPrefix true < 2^62)
  have id : q.dictionary = f := by
    have src := File.read_iff.mpr wire
    rw [File.read_iff.mpr old] at src
    exact Option.some.inj src
  obtain ⟨first,second,eq⟩ : ∃ a b, q.records = [a,b] := by
    have len := congrArg List.length inputs
    rw [List.length_map,List.length_cons,List.length_cons,List.length_nil] at len
    generalize q.records = rs at len ⊢
    rcases rs with _|⟨a,_|⟨b,tail⟩⟩
    · simp at len
    · simp at len
    · have z := List.length_eq_zero_iff.mp (Nat.succ.inj (Nat.succ.inj len))
      exact ⟨_,_,by rw [z]⟩
  rw [eq] at inputs each
  rw [id] at each
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at inputs
  obtain ⟨rfl,rfl,_⟩ := inputs
  have left : Group.plan s true dict [first.input] = some ⟨f,[first]⟩ :=
    plan_iff.mpr ⟨wire,rfl,List.forall_mem_singleton.mpr (each _ (by simp))⟩
  have right : Group.plan s true dict [second.input] = some ⟨f,[second]⟩ :=
    plan_iff.mpr ⟨wire,rfl,List.forall_mem_singleton.mpr (each _ (by simp))⟩
  have a : Valid f.lz.length [first.client] := (plan_iff.mp left).support
  have b : Valid f.lz.length [second.client] := (plan_iff.mp right).support
  have both : Valid f.lz.length ([first.client]++[second.client]) :=
    List.forall_mem_append.mpr ⟨a,b⟩
  simp only [joinOne,encodeOne,left,right,Batch.clients,eq,List.map_cons,List.map_nil]
  rw [grouped a b cap,fold,Common.exact (bounded both cap)]
  rw [optimalCut,fold];rfl

theorem achieved (s : Standard) :
    Correct s (encodeOne s (files d).put d) (joinOne s (files d).put d) := by
  intro x y b hit
  have eq := pair s (dictionary file_limit) x y b hit
  have len : (files d).lz.length = d := by simp [files]
  rwa [len] at eq

end RCompress.Shared.Group.Physical
