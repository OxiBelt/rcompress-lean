import Experiments.MACellsStudy
import Experiments.MABudgetStudy
import Experiments.MASmallStudy
import Experiments.MABankStudy
import Experiments.MACutStudy
import Experiments.MAFastStudy
import Experiments.MAFenceStudy
import Experiments.MARealStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MACells"] => Experiments.MACellsStudy.run
  | ["MABudget"] => Experiments.MABudgetStudy.run
  | ["MASmall"] => Experiments.MASmallStudy.run
  | ["MABank"] => Experiments.MABankStudy.run
  | ["MACut"] => Experiments.MACutStudy.run
  | ["MAFast"] => Experiments.MAFastStudy.run
  | ["MAFence"] => Experiments.MAFenceStudy.run
  | ["MAReal"] => Experiments.MARealStudy.run
  | _ => throw <| IO.userError "Choose MACells, MABudget, MASmall, MABank, MACut, MAFast, MAFence, MAReal."
