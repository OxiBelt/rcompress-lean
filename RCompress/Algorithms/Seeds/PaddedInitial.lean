import RCompress.Algorithms.Seeds.EndSlice

import RCompress.Pipeline.TapeStream

namespace RCompress.LZ.Seed

def fixed (w : Nat) (a : Array UInt8) := padded w (recent w a)
def fixedList (w : Nat) (h : Bytes) := padded w (retain w h).toArray

theorem fixedEq (w : Nat) (a : Array UInt8) :
    fixed w a = Ring.start w a.toList := by
  rw [fixed,fresh (by rw [extent];omega),suffix,Ring.start]

theorem listEq (w : Nat) (h : Bytes) :
    fixedList w h = Ring.start w h := by
  rw [fixedList,fresh (by rw [List.size_toArray,retain_length];omega),List.toList_toArray,Ring.start]

def direct (w : Nat) (a : Array UInt8) : Tape := ⟨fixed w a,#[]⟩
def directList (w : Nat) (h : Bytes) : Tape := ⟨fixedList w h,#[]⟩

theorem resume {α : Type} (f : Tape → α) (w : Nat) (a : Array UInt8) :
    f (direct w a) = f (Tape.init w a.toList) := by rw [direct,fixedEq,Tape.init]

theorem resumeList {α : Type} (f : Tape → α) (w : Nat) (h : Bytes) :
    f (directList w h) = f (Tape.init w h) := by rw [directList,listEq,Tape.init]

theorem simulate (e : Tape.Engine) (p : Limits) (a : Array UInt8) (k : Nat) (ts : List Token) :
    Tape.run e p (direct p.window a) k ts =
      Tape.project (direct p.window a) (feed p (start p a.toList k) ts) := by
  rw [direct,fixedEq]
  exact Tape.run_eq (Tape.initial _ _) e k ts

end RCompress.LZ.Seed
