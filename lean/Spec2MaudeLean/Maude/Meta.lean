/-!
# Maude metarepresentation text

`scripts/export-maude.sh` asks Maude (META-LEVEL, `set print mixfix off`) for the
metarepresentation of each module. Maude prints it in prefix form:
`head(arg, ..., arg)` or a bare token, where a token keeps Maude's backquote escapes
(`` _`[_`] ``, `` '`[Rat`,FindResult`] ``). This file reads that text into a generic tree
(`GTerm`) and prints it back. No Maude mixfix syntax is parsed here: Maude's own parser
has already resolved it.

These functions are trusted parsing code (`partial`), not part of any proof.
-/

namespace Maude.Meta

/-- A printed metaterm: a head token and its arguments (none for a bare token). -/
inductive GTerm where
  | node (head : String) (args : List GTerm)
  deriving Repr, Inhabited, BEq

def GTerm.head : GTerm → String
  | .node h _ => h

def GTerm.args : GTerm → List GTerm
  | .node _ as => as

/-- Tokens: `(`, `)`, `,`, and maximal runs of other non-space characters, where a
backquote escapes the next character and a string literal is one token. -/
def tokenize (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let mut out : Array String := #[]
  let mut cur : String := ""
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '`' && i + 1 < cs.size then
      cur := cur.push c |>.push cs[i+1]!
      i := i + 2
    else if c == '"' then
      cur := cur.push c
      i := i + 1
      while i < cs.size && cs[i]! != '"' do
        if cs[i]! == '\\' && i + 1 < cs.size then
          cur := cur.push cs[i]! |>.push cs[i+1]!
          i := i + 2
        else
          cur := cur.push cs[i]!
          i := i + 1
      if i < cs.size then
        cur := cur.push '"'
        i := i + 1
    else if c.isWhitespace || c == '(' || c == ')' || c == ',' then
      if !cur.isEmpty then
        out := out.push cur
        cur := ""
      if !c.isWhitespace then out := out.push (String.singleton c)
      i := i + 1
    else
      cur := cur.push c
      i := i + 1
  if !cur.isEmpty then out := out.push cur
  return out

/-- Parse one metaterm starting at token `i`; returns the term and the next index. -/
partial def parseAt (ts : Array String) (i : Nat) : Except String (GTerm × Nat) := do
  let some h := ts[i]? | throw "unexpected end of metaterm"
  if h == "(" || h == ")" || h == "," then throw s!"unexpected `{h}` at token {i}"
  if ts[i+1]? == some "(" then
    let mut args : Array GTerm := #[]
    let mut j := i + 2
    repeat
      let (a, j') ← parseAt ts j
      args := args.push a
      match ts[j']? with
      | some "," => j := j' + 1
      | some ")" => return (.node h args.toList, j' + 1)
      | t => throw s!"expected `,` or `)` after argument of {h}, got {t}"
    throw "unreachable"
  else
    return (.node h [], i + 1)

def parse (s : String) : Except String GTerm := do
  let ts := tokenize s
  let (t, j) ← parseAt ts 0
  if j != ts.size then throw s!"trailing tokens after metaterm: {ts[j]!}"
  return t

/-- The token sequence of a metaterm, as `tokenize` would read its printed form. -/
partial def GTerm.tokens : GTerm → Array String
  | .node h [] => #[h]
  | .node h as =>
    let inner := as.toArray.map GTerm.tokens
    let sep := inner.toList.intersperse #[","]
    #[h, "("] ++ sep.foldl (· ++ ·) #[] ++ #[")"]

partial def GTerm.render : GTerm → String
  | .node h [] => h
  | .node h as => h ++ "(" ++ ", ".intercalate (as.map GTerm.render) ++ ")"

/-- One `reduce` of the export file: its command line, result sort, and metaterm text. -/
structure Result where
  command : String
  sort : String
  text : String

/-- Split raw Maude output into its `reduce ... / result Sort: term` blocks. -/
def results (output : String) : Except String (Array Result) := do
  let mut out : Array Result := #[]
  let mut cmd : Option String := none
  let mut cur : Option (String × String × Array String) := none
  let finish (out : Array Result) (cur : Option (String × String × Array String)) : Array Result :=
    match cur with
    | some (c, s, lines) => out.push ⟨c, s, "\n".intercalate lines.toList⟩
    | none => out
  for line in output.splitOn "\n" do
    if line.startsWith "==========" || line == "Bye." then
      out := finish out cur
      cur := none
    else if line.startsWith "reduce in " then
      cmd := some line
    else if line.startsWith "result " then
      let rest := (line.drop 7).toString
      match rest.splitOn ": " with
      | sort :: text =>
        let some c := cmd | throw s!"result without a reduce command: {line.take 80}"
        cur := some (c, sort, #[": ".intercalate text])
      | [] => throw s!"malformed result line: {line.take 80}"
    else
      match cur with
      | some (c, s, lines) => cur := some (c, s, lines.push line)
      | none => if line.trimAscii.toString != "" then throw s!"unexpected Maude output: {line.take 120}"
  return finish out cur

end Maude.Meta
