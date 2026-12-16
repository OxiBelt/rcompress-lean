import RCompress.Formats.Deflate.Learned.LearnedWalk

namespace RCompress.Deflate.Learned.Reach
open LZ Wave Wave.Joint Wave.Local.Skip

def Plan.report (p : Plan) (s : Policy p.support) :=
  p.sweep s (p.request.source.length+1) 0 (Cache.init p.window)

def Plan.outputs (p : Plan) (s : Policy p.support) :=
  Joint.finish (Flat.tariff p.rate p.fixed) (p.report s).root

def schedule (b : Model) (k : Quote.Layout) (m : Wave.Local.Skip.Mode) (r : Request) :=
  let p := plan b k r
  p.outputs (quick (search p.support 9 m))

variable (b : Model) (k : Quote.Layout) (r : Request)

theorem measured (s : Policy (mask b r.work.cap)) :
    ((plan b k r).report s).Exact (trace r (Quote.reader b k) (r.source.length+1))
      (r.source.length+1) :=
  (Tracks.init b k r).correct s (Nat.zero_le _) (fuel := r.source.length+1) (by omega)

theorem agrees (s : Policy (mask b r.work.cap)) :
    (plan b k r).outputs s = Quote.masked b k r := by
  have sz : r.work.restricted.input.size = r.history.length+r.source.length := by
    simp [Work.restricted,HistoryGraph.clip,Graph.indexed,Work.input,JointFixed.Request.work]
  have same := (measured b k r s).1
  simp only [trace,Nat.add_sub_cancel,sz] at same
  exact congrArg (Joint.finish (Flat.tariff (Quote.reader b k) b.fixed)) same

theorem ordered (m : Wave.Local.Skip.Mode) (wide : 0 < r.width) :
    schedule b k m r = baseline b r := by
  have eq := agrees b k r (quick (search (mask b r.work.cap) 9 m))
  exact eq.trans ((Quote.identity r b k).trans (Quote.ordered b k r wide))

theorem valid (m : Wave.Local.Skip.Mode) (wide : 0 < r.width) :
    Final b r r.work.routes (schedule b k m r) := by
  rw [ordered b k r m wide]
  exact ready b wide

theorem globally (m : Wave.Local.Skip.Mode) (wide : 0 < r.width) (deep : r.work.Full) :
    Final b r r.work.domain (schedule b k m r) :=
  full deep (valid b k r m wide)

end RCompress.Deflate.Learned.Reach
