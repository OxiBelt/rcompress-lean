import Experiments.MAFreezeStudy
import Experiments.MAAgendaStudy
import Experiments.MAStoreStudy
import Experiments.MAWriteStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MAFreeze"] => Experiments.MAFreezeStudy.run
  | ["MAAgenda"] => Experiments.MAAgendaStudy.run
  | ["MAStore"] => Experiments.MAStoreStudy.run
  | ["MAWrite"] => Experiments.MAWriteStudy.run
  | _ => throw <| IO.userError "Choose MAFreeze, MAAgenda, MAStore, MAWrite."
