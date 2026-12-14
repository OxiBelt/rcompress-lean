import RCompress.Cost.SeriesRatio

namespace RCompress.Zstd.Compact.Ratio

def compressed (last : Bool) (seq : Bytes) : Block :=
  ⟨last,2,3+seq.length,[12,0,0]++seq⟩

def history : Block := ⟨false,1,4,[0]⟩
def start (last : Bool) := compressed last [128,1,84,0,0,0,1]
def againBlock (last : Bool) := compressed last [128,1,252,1]
def silent (last : Bool) := compressed last [128,0]

def copies (block : Bool → Block) (n : Nat) :=
  List.replicate n (block false) ++ [block true]

def standard (n : Nat) := history::start false::copies againBlock n
def numeric (n : Nat) := copies silent n

def input (bs : List Block) := plainHeader.bytes++body bs

end RCompress.Zstd.Compact.Ratio
