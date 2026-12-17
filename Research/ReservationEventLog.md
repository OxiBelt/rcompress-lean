# Separate packet observations from history charges

[BoundaryEvent](../RCompress/Algorithms/Reservation/BoundaryEvent.lean) records parser phase, delivered length, pending length, unread bit count and current acceptance. A live phase carries its logical horizon. A completed phase carries no capacity, because the decoder can retire its history. Keep the acceptance bit separate from the syntax phase.

The independent evaluator reads the total produced length from the full parser and subtracts the delivered count. It never consults a reservation schedule. [OBEventStudy](../Experiments/OBEventStudy.lean) checks equality across early cuts of stored, compressed, malformed and empty inputs in [OBEvent](Data/OBEvent.csv). The event is small, but retaining an event per packet grows with packet count. Reproduce with `lake exe GrowthQuoteStudy OBEvent | cmp - Research/Data/OBEvent.csv`.
