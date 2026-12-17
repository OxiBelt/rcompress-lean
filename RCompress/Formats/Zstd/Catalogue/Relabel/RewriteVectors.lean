import RCompress.Formats.Zstd.Catalogue.Relabel.WholeRewrite
import RCompress.Formats.Zstd.Catalogue.RegistryReport

namespace RCompress.Zstd.Catalogue.Relabel

variable {c d : Contract} {a : Store c} {b : Store d}
  {f : Route} {xs ys : Bytes}

theorem packets (hit : rewrite a.settings b.settings f xs = some ys) (k : Nat)
    (before after : List Bytes) (left : before.flatten = xs) (right : after.flatten = ys) :
    (a.file k before).toOption = (b.file k after).toOption := by
  rw [Store.fileEq,Store.fileEq,Report.exact,Report.exact,left,right]
  exact roundTrip hit k

theorem successful (hit : rewrite a.settings b.settings f xs = some ys) (k : Nat)
    (before after : List Bytes) (left : before.flatten = xs) (right : after.flatten = ys)
    (out : Bytes) : a.file k before = .ok out ↔ b.file k after = .ok out := by
  rw [Store.fileEq,Store.fileEq,Report.lifted,Report.lifted,Report.exact,Report.exact,left,right,
    roundTrip hit]

end RCompress.Zstd.Catalogue.Relabel
