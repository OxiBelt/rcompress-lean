import RCompress.Algorithms.FactorOffers

namespace RCompress.Brotli.Run.Aux.Factor
open PrefixCode

theorem accurate : Accurate menu := by
  constructor
  · intro bs o ok hit
    rcases List.mem_append.mp hit with one|many
    · exact single_quoted one
    · exact (possible ok many).elim regular_quoted
  · intro bs y ok hit
    rcases List.mem_append.mp hit with one|many
    · exact ⟨y,List.mem_append_left _ one,Nat.le_refl _⟩
    obtain ⟨x,mem,cheap⟩ := covers ok (Aux.possible ok many).1
    exact ⟨x,List.mem_append_right _ mem,cheap⟩

def header := writeFrom menu
def complex := fromMenu menu

theorem exact (limit : Nat) (ws : List Nat) (size : ws.length ≤ limit) (fit : Fits ws 15)
    (full : used ws 15 = 32768) :
    ∃ bits, header limit ws = some bits ∧ BestHeader limit ws bits ∧
      bits.length ≤ 38+4*(trim ws).length ∧ (describe limit ws).map List.length = some bits.length := by
  obtain ⟨bits,found,best,bound⟩ := accurate.optimal size fit full
  obtain ⟨base,chosen,opt,_⟩ := optimal_description size fit full
  exact ⟨bits,found,best,bound,by rw [chosen,Option.map_some,agree opt best]⟩

end RCompress.Brotli.Run.Aux.Factor
