import Experiments.NXPendingStudy
import Experiments.NXAdvanceStudy
import Experiments.NXInvoiceStudy
import Experiments.NXRouteStudy
import Experiments.NXTapeStudy
import Experiments.NXChargeStudy
import Experiments.NXGrowStudy
import Experiments.NXPushStudy
import Experiments.NXBytesStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NXPending"] => Experiments.NXPendingStudy.run
  | ["NXAdvance"] => Experiments.NXAdvanceStudy.run
  | ["NXInvoice"] => Experiments.NXInvoiceStudy.run
  | ["NXRoute"] => Experiments.NXRouteStudy.run
  | ["NXTape"] => Experiments.NXTapeStudy.run
  | ["NXCharge"] => Experiments.NXChargeStudy.run
  | ["NXGrow"] => Experiments.NXGrowStudy.run
  | ["NXPush"] => Experiments.NXPushStudy.run
  | ["NXBytes"] => Experiments.NXBytesStudy.run
  | _ => throw <| IO.userError "Choose NXPending, NXAdvance, NXInvoice, NXRoute, NXTape, NXCharge, NXGrow, NXPush, NXBytes."
