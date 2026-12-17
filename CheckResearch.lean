import Std

/-!
Check the local inline link style used by README and the research notes.
This is a navigation check. The independent theorem lookup remains in
Evidence.lean. No network access or external programs are needed.
-/
namespace ResearchLinks
open System

def localLinks (body : String) : List String :=
  (body.splitOn "](").tail.filterMap fun piece =>
    let path := (piece.takeWhile (· != ')')).toString
    if path.startsWith "https://" || path.startsWith "http://" then none else some path

def identifiers (body : String) : List String :=
  (body.splitOn "lake exe ").tail.filterMap fun piece =>
    let key := (piece.takeWhile fun c => c.isAlphanum || c == '_' || c == '-').toString
    if key.isEmpty then none else some key

def executables (toml : String) : Std.HashSet String := Id.run do
  let mut keys : Std.HashSet String := {}
  for entry in (toml.splitOn "[[lean_exe]]").tail do
    let some line := (entry.splitOn "\n").find? (·.startsWith "name = \"") | continue
    if let some key := (line.splitOn "\"")[1]? then keys := keys.insert key
  return keys

def heading (line : String) : String :=
  let s := (line.dropWhile (· == '#')).toString.trimAscii.toString.toLower
  String.ofList <| (s.toList.filter fun c => c.isAlphanum || c == '-' || c == ' ').map
    fun c => if c == ' ' then '-' else c

def fragment (file : FilePath) (key : String) : IO Bool := do
  let lines := (← IO.FS.readFile file).splitOn "\n"
  if file.extension == some "lean" then
    let [first,last] := key.splitOn "-" | return false
    unless first.startsWith "L" && last.startsWith "L" do return false
    let some a := (first.drop 1).toString.toNat? | return false
    let some b := (last.drop 1).toString.toNat? | return false
    let limit := if lines.getLast? == some "" then lines.length-1 else lines.length
    return 0 < a && a ≤ b && b ≤ limit
  return lines.any fun line => line.startsWith "#" && heading line == key

def checkLink (source : FilePath) (link : String) : IO Unit := do
  let parts := link.splitOn "#"
  let rel := parts.headD ""
  let target := if rel.isEmpty then source else (source.parent.getD ".") / rel
  unless ← target.pathExists do throw <| IO.userError s!"Missing {target} from {source}"
  if let some key := parts[1]? then
    unless ← fragment target key do throw <| IO.userError s!"Missing {link} from {source}"

def fences (file : FilePath) (body : String) : IO Unit := do
  let mut inside := false
  for line in body.splitOn "\n" do
    if line.startsWith "```" then
      if inside && line.trimAscii.toString != "```" then
        throw <| IO.userError s!"Text on closing fence in {file}"
      inside := !inside
  if inside then throw <| IO.userError s!"Unclosed fenced block in {file}"

def check : IO Unit := do
  let keys := executables (← IO.FS.readFile "lakefile.toml")
  let first := localLinks (← IO.FS.readFile "README.md")
  let guide := localLinks (← IO.FS.readFile "Research/Guide.md")
  let listed := Std.HashSet.ofList <| (first ++ guide).map fun link =>
    ((link.splitOn "#").headD "").splitOn "/" |>.getLast?.getD ""
  let mut files : Array FilePath := #["README.md"]
  for item in ← (FilePath.mk "Research").readDir do
    if item.path.extension == some "md" then
      unless listed.contains item.fileName do
        throw <| IO.userError s!"Missing guide or README entry for {item.path}"
      files := files.push item.path
  let mut links := 0
  let mut commands := 0
  for file in files do
    let body ← IO.FS.readFile file
    fences file body
    for link in localLinks body do
      checkLink file link
      links := links+1
    for key in identifiers body do
      unless keys.contains key do throw <| IO.userError s!"Unknown Lake executable {key} in {file}"
      commands := commands+1
  IO.println s!"Checked {files.size} documents with {links} local links and {commands} executable references"

end ResearchLinks

def main : IO Unit := ResearchLinks.check
