/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

Prints the statement of a theorem, and what it speaks of: the definitions of this project are printed
too, those of the specification and of the translated code are named with their file. tools/check_proofs.py puts
the imports before this text and one `#statement_of` per theorem after it, and compares the output with
statements/rust.txt.
-/

open Lean Elab Command

-- An arrow would hide which conversion is made.
set_option pp.coercions false

namespace ShrincsProofs.Statements

/-- The definitions of `library` that `expression` names, directly or through another one. A theorem that
a definition uses is left out: the kernel has checked it, and it adds nothing to what is said. -/
partial def namedDefinitions (environment : Environment) (library : Name) (found : Array Name)
    (expression : Expr) : Array Name :=
  expression.getUsedConstants.foldl (init := found) fun found constant =>
    let isOurs := match environment.getModuleIdxFor? constant with
      | some index => library.isPrefixOf environment.header.moduleNames[index.toNat]!
      | none => false
    if !isOurs || found.contains constant then
      found
    else
      match environment.find? constant with
      | some (.thmInfo _) => found
      | some information =>
        let withType := namedDefinitions environment library (found.push constant) information.type
        match information.value? with
        | some value => namedDefinitions environment library withType value
        | none => withType
      | none => found

/-- The module that holds a definition. -/
def moduleOf (environment : Environment) (constant : Name) : Name :=
  match environment.getModuleIdxFor? constant with
  | some index => environment.header.moduleNames[index.toNat]!
  | none => .anonymous

/-- `#statement_of theorem in module, …`: the modules listed hold the specification and the translation. -/
elab "#statement_of " theoremName:ident " read_in " readModules:ident,* : command => do
  let environment ← getEnv
  let asked := theoremName.getId
  let some information := environment.find? asked | throwError "{asked}: no such theorem"
  let readModules := readModules.getElems.map (·.getId)
  let mut lines := #[m!"theorem {asked} :{indentExpr information.type}"]
  for definition in namedDefinitions environment `ShrincsProofs #[] information.type do
    let holder := moduleOf environment definition
    if readModules.contains holder then
      -- Named once, and only what the statement itself names: its file is pinned.
      if information.type.getUsedConstants.contains definition then
        lines := lines.push m!"  {definition}: {holder}"
    else
      let some value := (environment.find? definition).bind (·.value?)
        | throwError "{definition}: a statement that speaks of something that is not a definition"
      lines := lines.push m!"def {definition} :={indentExpr value}"
  logInfo (MessageData.joinSep lines.toList "\n")

end ShrincsProofs.Statements
