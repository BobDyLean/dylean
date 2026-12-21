module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Tactic.TryThis
public meta import DY.Meta.HasElaborator

open Lean Syntax Elab Command

/-!
# The family of `combine%` commands

## `combine% part`

To be written.

## `combine% toplevel`

To be written.

## `combine% class`

To be written.

## `combine% def`

To be written.

## Configuring `combine% part` and `combine% toplevel`

To be written.

## Configuring `combine% class`

To be written.

-/

namespace DY.Meta.CombineMacro

/--
  Dummy structure, used when `combine% def` registers a constant.
-/
public
structure PartList where

/--
  Dummy structure, used when `combine% option` registers a constant.
-/
public
structure CombineOption where

/--
  Dummy structure, used when `combine% component` registers a constant.
-/
public
structure CombineComponent where

public meta
def explicitNameOfBracketedBinder (stx: TSyntax ``Lean.Parser.Term.bracketedBinder): TSyntaxArray `ident :=
  match stx with
  | `(bracketedBinder|($ids* $[: $ty?]? $(_annot?)?)) =>
    (ids.map (fun x =>
      -- assume there is no hole
      -- (this will raise an error message somewhere later, but maybe we can fail more nicely?)
      (⟨ x.raw ⟩: TSyntax `ident)
    ))
  | _  => #[]

/-- A part, possibly with arguments. -/
public
syntax combine_part := colGt ident (colGt term:arg)*

/-- A splice of a list `L` that was previously declared using `combine% def L := ...`. -/
public
syntax combine_splice := colGt "..." ident

public
syntax combine_item := combine_splice <|> combine_part

/-- An option for combining a component. -/
public
syntax combine_option := " +" noWs ident

/-- A component, possibly with options and with parameters. -/
public
syntax combine_component := ident combine_option* bracketedBinder*

/-- A list of components and parts to combine. -/
public
syntax combine_phrase := combine_component,+,? " from " combine_item,*,?

/-- A list of components and parts to combine, when components take no options nor parameters. -/
public
syntax combine_bare_phrase := ident,+,? " from " combine_item,*,?

/-- An instance field of a class: `[T]`. -/
public
syntax combine_field := "[" term "]"

public
syntax combine_class_item := combine_field <|> combine_bare_phrase

/--
  Internal syntax for `combine% class`,
  which expands the `combine_fields` macros on
  `D from P1, ..., Pn`,
  and expects the expansion to be
  `[D.Def] [D has% P1] ... [D has% Pn]`
  (i.e. a sequence of `combine_field`).
  Users can therefore define macros on `combine_fields`
  to control the behavior of `combine% class`.
-/
declare_syntax_cat combine_fields

/--
  "input" for macros on `combine_fields`
-/
syntax ident " from " combine_part,*,? : combine_fields

/--
  "output" for macros on `combine_fields`
-/
syntax combine_field+ : combine_fields

declare_syntax_cat combine_kind (behavior := symbol)
syntax &"part" : combine_kind
syntax &"toplevel" : combine_kind

/--
  Internal syntax for `combine% part` and `combine% toplevel`,
  which expands to a sequence of `combine_one%`.
  Users can therefore define macros on `combine_one%`
  to control the behavior of `combine% part` and `combine% toplevel`.
-/
syntax (name := combineOneCmd) "combine_one% " combine_kind ident combine_option* bracketedBinder* " from " combine_part,*,? : command

/--
  Makes the current namespace a part which is the combination of other parts.
  This part can have parameters,
  either before `:` for parameters that are shared by all components,
  or after the component name for component-specific parameters.
  Every declaration it creates is public.
-/
syntax (name := combinePartCmd) withPosition("combine% " &"part " (bracketedBinder+ " : ")? combine_phrase) : command

/--
  Like `combine% part`, and adds a "try this" with the code it generates.
-/
syntax (name := combinePartSuggestCmd) withPosition("combine% " &"part? " (bracketedBinder+ " : ")? combine_phrase) : command

/--
  Creates a top-level instance of a component,
  defined as the combination of a list of parts.
  Every declaration it creates is public.
-/
syntax (name := combineToplevelCmd) withPosition("combine% " &"toplevel " combine_bare_phrase) : command

/--
  Like `combine% toplevel`, and adds a "try this" with the code it generates.
-/
syntax (name := combineToplevelSuggestCmd) withPosition("combine% " &"toplevel? " combine_bare_phrase) : command

/--
  Creates a bundle typeclass for a list of components and parts.
  This is useful to avoid the local context
  to contain `[Di.Def]` for several i
  and `[Di has% Pj]` for several i, j,
  effectivery bundling them into one typeclass.
-/
syntax (name := combineClassCmd) (docComment)? (visibility)? withPosition("combine% " "class " ident bracketedBinder* (" extends " term,+)? " where" many1Indent(combine_class_item)) : command

/--
  Like `combine% class`, and adds a "try this" with the code it generates.
-/
syntax (name := combineClassSuggestCmd) (docComment)? (visibility)? withPosition("combine% " &"class? " ident bracketedBinder* (" extends " term,+)? " where" many1Indent(combine_class_item)) : command

/--
  Declares a component, with the name of the typeclass that enables it.
-/
syntax (name := combineComponentCmd) withPosition("combine% " &"component " ident " := " ident) : command

/--
  Declares the option `+name` of a component.
-/
syntax (name := combineOptionCmd) (docComment)? withPosition("combine% " &"option " ident combine_option) : command

/--
  Registers a list of parts, that can later be spliced with the syntax `...L`.
  Caveat: using `...L` effectively copy-paste the syntax of `L`'s definition,
  meaning that namespace resolution of `L`'s components are not done at its definition,
  but at its usage.
-/
syntax (name := combineDefCmd) (docComment)? (visibility)? withPosition("combine% " "def " ident " := " combine_item,*,?) : command

public meta
structure CombineExplicitConfig where
  name: Name
  combineName: Name
  /-- e.g. Foo (Bar.internal $args* $id) -/
  internalOutTypeStx: (args: TSyntaxArray `term) → (id: TSyntax `term) → MacroM (TSyntax `term)
  /-- e.g. Foo (Bar $args*) -/
  outTypeStx: (args: TSyntaxArray `term) → MacroM (TSyntax `term)
  isTheorem: Bool

public meta
structure CombineExplicitSimpleConfig where
  name: Name
  refereeName: Name
  combineName: Name
  outTypeName: Name
  isTheorem: Bool

public meta
def CombineExplicitConfig.makeSimple (config: CombineExplicitSimpleConfig): CombineExplicitConfig :=
  let refStx := Lean.mkIdent config.refereeName
  let refInternalStx := Lean.mkIdent (config.refereeName ++ `internal)
  let outTypeStx := Lean.mkIdent config.outTypeName
  {
    name := config.name
    combineName := config.combineName
    internalOutTypeStx := fun args id =>
      `(term| $outTypeStx ($refInternalStx $args* $id))
    outTypeStx := fun args =>
      `(term| $outTypeStx ($refStx $args*))
    isTheorem := config.isTheorem
  }

public meta
def combineExplicit (params: TSyntaxArray ``Lean.Parser.Term.bracketedBinder) (sources: TSyntaxArray ``combine_part) (config: CombineExplicitConfig): MacroM (TSyntaxArray `command) := do
  let argsTarget := params.flatMap explicitNameOfBracketedBinder

  let mut arms := #[]
  for i in [:sources.size] do
    let `(combine_part| $nameSource:ident $argsSource* ) := sources[i]! | panic! "??"
    let fullIdSource := mkIdentFrom nameSource (nameSource.getId.modifyBase (. ++ config.name)) (canonical := true)
    let arm ← `(Parser.Term.matchAltExpr| | $(quote i) => $fullIdSource $argsSource*)
    arms := arms.push arm

  -- workaround for https://github.com/leanprover/lean4/issues/9292
  arms := arms.push (← `(Parser.Term.matchAltExpr| | ⟨ _+$(quote sources.size), _ ⟩ => False.elim (by grind)))

  let nSourcesStx: TSyntax `term := quote sources.size
  let internalNameStx := mkIdent (config.name ++ `internal)
  let internalOutTypeStx ← config.internalOutTypeStx argsTarget (← `(ident| id))
  -- TODO: how to avoid duplication below?
  let defInternalStx ←
    if config.isTheorem then
      `(command|
        public
        theorem $internalNameStx $params*: (id: Fin $nSourcesStx) → $internalOutTypeStx := fun $arms:matchAlt*
      )
    else
      `(command|
        @[expose]
        public
        def $internalNameStx $params*: (id: Fin $nSourcesStx) → $internalOutTypeStx := fun $arms:matchAlt*
      )

  let nameStx := mkIdent config.name
  let combineStx := mkIdent config.combineName
  let outTypeStx ← config.outTypeStx argsTarget
  -- TODO: how to avoid duplication below?
  let defStx ←
    if config.isTheorem then
      `(command|
        public
        theorem $nameStx $params*: $outTypeStx := $combineStx ($internalNameStx $argsTarget*)
      )
    else
      `(command|
        @[expose, instance_reducible]
        public
        def $nameStx $params*: $outTypeStx := $combineStx ($internalNameStx $argsTarget*)
      )

  return #[defInternalStx, defStx]

public meta
structure CombineTypeclassConfig where
  /-- e.g. Tc (Foo.internal $args* $id) -/
  internalIdStx: (args: TSyntaxArray `term) → (id: TSyntax `term) → MacroM (TSyntax `term)
  /-- e.g. Tc ($name.Foo $args*) -/
  internalStx: (name: TSyntax `ident) → (args: TSyntaxArray `term) → MacroM (TSyntax `term)
  /-- e.g. Tc (FooFoo.combine (Foo.internal $args*)) -/
  combineStx: (args: TSyntaxArray `term) → MacroM (TSyntax `term)
  /-- e.g. Tc (Foo $args*) -/
  finalStx: (args: TSyntaxArray `term) → MacroM (TSyntax `term)
  useInferInstanceAs: Bool := true

public meta
structure CombineTypeclassSimpleConfig where
  /-- e.g. Foo -/
  refereeName: Name
  /-- e.g. Foo.internal -/
  refereeInternalName: Name := refereeName ++ `internal
  /-- e.g. FooFoo.combine -/
  combineName: Name
  /-- e.g. Tc -/
  outTypeName: Name
  useInferInstanceAs: Bool := true

public meta
def CombineTypeclassConfig.makeSimple (config: CombineTypeclassSimpleConfig): CombineTypeclassConfig :=
  let refStx := Lean.mkIdent config.refereeName
  let refInternalStx := Lean.mkIdent config.refereeInternalName
  let combineStx := Lean.mkIdent config.combineName
  let outTypeStx := Lean.mkIdent config.outTypeName
  {
    internalIdStx args id := `(term| $outTypeStx ($refInternalStx $args* $id))
    internalStx name args := do
      let internalFooStx := Lean.mkIdentFrom name (name.getId.modifyBase (. ++ config.refereeName)) (canonical := true)
      `(term| $outTypeStx ($internalFooStx $args*))
    combineStx args := `(term| $outTypeStx ($combineStx ($refInternalStx $args*)))
    finalStx args := `(term| $outTypeStx ($refStx $args*))
    useInferInstanceAs := config.useInferInstanceAs
  }

public meta
def combineTypeclass (params: TSyntaxArray ``Lean.Parser.Term.bracketedBinder) (sources: TSyntaxArray ``combine_part) (config: CombineTypeclassConfig): MacroM (TSyntaxArray `command) := do
  let argsTarget := params.flatMap explicitNameOfBracketedBinder

  let mut arms := #[]
  for i in [:sources.size] do
    let `(combine_part| $nameSource:ident $argsSource* ) := sources[i]! | panic! "??"
    let internalStx ← config.internalStx nameSource argsSource
    let armStxAux ←
      if config.useInferInstanceAs then
        `(term| inferInstanceAs ($internalStx))
      else
        -- option to work around issue in Trace.publishable_of_baseAttackerKnows.Part
        `(term| (inferInstance: ($internalStx)))
    let arm ← `(Parser.Term.matchAltExpr| | $(quote i) => $armStxAux)
    arms := arms.push arm

  -- workaround for https://github.com/leanprover/lean4/issues/9292
  arms := arms.push (← `(Parser.Term.matchAltExpr| | ⟨ _+$(quote sources.size), _ ⟩ => False.elim (by grind)))

  let outTypeInternalStx ← config.internalIdStx argsTarget (← `(ident| id))
  let wfStxInternal ← `(command|
    public
    instance $params:bracketedBinder*: ∀ id, $outTypeInternalStx
      $arms:matchAlt*
  )

  let outTypeStx ← config.finalStx argsTarget
  let combineTypeStx ← config.combineStx argsTarget
  let wfStxAux ←
    if config.useInferInstanceAs then
      `(term| inferInstanceAs ($combineTypeStx))
    else
      -- option to work around issue in Trace.publishable_of_baseAttackerKnows.Part
      `(term| (inferInstance: ($combineTypeStx)))
  let wfStx ← `(command|
    public
    instance $params:bracketedBinder*: $outTypeStx :=
      $wfStxAux
  )

  return #[wfStxInternal, wfStx]

public meta
structure HasStepConfig where
  /-- e.g. HasStep (Foo.internal $args* $id) (FooFoo.combine (Foo.internal $args*)) -/
  sourceInstanceStx: (args: TSyntaxArray `term) → (id: TSyntax `term) → MacroM (TSyntax `term)
  /-- e.g. HasStep ($name.Foo $argsSource*) (Foo $argsTarget) -/
  targetInstanceStx: (name: TSyntax `ident) → (argsSource argsTarget: TSyntaxArray `term) → MacroM (TSyntax `term)

public meta
structure HasStepSimpleConfig where
  name: Name
  internalName: Name := name ++ `internal
  combineName: Name
  hasStepName: Name

public meta
def HasStepConfig.makeSimple (config: HasStepSimpleConfig): HasStepConfig :=
  let fooInternalStx := Lean.mkIdent config.internalName
  let fooStx := Lean.mkIdent config.name
  let combineStx := Lean.mkIdent config.combineName
  let hasStepStx := Lean.mkIdent config.hasStepName
  {
    sourceInstanceStx args id := `(term| $hasStepStx ($fooInternalStx $args* $id) ($combineStx ($fooInternalStx $args*)))
    targetInstanceStx name argsSource argsTarget :=
      let sourceFooStx := Lean.mkIdentFrom name (name.getId.modifyBase (. ++ config.name)) (canonical := true)
      `(term| $hasStepStx ($sourceFooStx $argsSource*) ($fooStx $argsTarget*))
  }

public meta
def mkHasStep (params: TSyntaxArray ``Lean.Parser.Term.bracketedBinder) (sources: TSyntaxArray ``combine_part) (config: HasStepConfig): MacroM (TSyntaxArray `command) := do
  let argsTarget := params.flatMap explicitNameOfBracketedBinder

  let mut cmds := #[]
  for i in [:sources.size] do
    let `(combine_part| $nameSource:ident $argsSource* ) := sources[i]! | panic! "??"
    let hasStepSourceStx ← config.sourceInstanceStx argsTarget (quote i)
    let hasStepTargetStx ← config.targetInstanceStx nameSource argsSource argsTarget
    let inst ← `(command|
      public
      instance $params:bracketedBinder* : $hasStepTargetStx :=
        inferInstanceAs ($hasStepSourceStx)
    )
    cmds := cmds.push inst

  return cmds

public meta
structure HasCombineConfig where
  /-- e.g. `Has (FooFoo.combine (Foo.internal $args*))` -/
  hasCombineStx: (args: TSyntaxArray `term) → MacroM (TSyntax `term)
  /-- e.g. `Has (Foo $args*)` -/
  hasStx: (args: TSyntaxArray `term) → MacroM (TSyntax `term)

/--
  This macro allows to derive `Has (Foo.internal id)` from `Has Foo`.
  It is useful in the context of lean4#13571.
  Since this issue only appears when defining top-level instances,
  we only use it in this scenario.
  We currently don't need it when relying on local instances,
  but this is an unintended behavior of Lean that might change in the future.
-/
public meta
def mkHasCombine (params: TSyntaxArray ``Lean.Parser.Term.bracketedBinder) (config: HasCombineConfig): MacroM (TSyntaxArray `command) := do
  let argsTarget := params.flatMap explicitNameOfBracketedBinder

  let hasCombineStx ← config.hasCombineStx argsTarget
  let hasStx ← config.hasStx argsTarget
  let hasCombineInstStx ← `(command|
      public
      instance $params:bracketedBinder* [$hasStx]: $hasCombineStx :=
        inferInstanceAs ($hasStx)
  )
  return #[hasCombineInstStx]

public meta
def isToplevel (kind: TSyntax `combine_kind): Bool :=
  match kind with
  | `(combine_kind| toplevel) => true
  | _ => false

meta
def optionName (option: TSyntax ``combine_option): Name :=
  match option with
  | `(combine_option| +$name:ident) => name.getId
  | _ => .anonymous

/-- Whether the option `+name` is present among `options`. -/
public meta
def hasOption (options: TSyntaxArray ``combine_option) (name: Name): Bool :=
  options.any (optionName · == name)

/--
  Get the identifier declared by `combine% option`.
  Do the first step of enabling go-to-definition and hover
  (i.e. set the identifier location and make it canonical);
  the second step is to enable these on the returned identifier
  (e.g. using `realizeGlobalConstNoOverloadWithInfo`).
-/
meta
def optionConstantIdent (component: Ident) (option: TSyntax ``combine_option): Ident :=
  mkIdentFrom option (component.getId ++ `CombineOption ++ optionName option) (canonical := true)

/-- Fails if `toplevel` is used. To be used for components that have no top-level form. -/
public meta
def expectPart (component: Name) (kind: TSyntax `combine_kind): MacroM Unit := do
  if isToplevel kind then
    Macro.throwErrorAt kind s!"the component `{component}` has no top-level form: it can only be used with `combine% part`"

/-- Stores the name of the class that enables the components, declared using `combine% component`. -/
public meta
initialize componentExt: MapDeclarationExtension Name ← mkMapDeclarationExtension

/-- Stores the syntax of parts declared using `combine% def`,  -/
public meta
initialize partListExt: MapDeclarationExtension (Array Syntax) ← mkMapDeclarationExtension

/--
  Forgets the SourceInfo of `stx`, to be used before it is stored in `partListExt`.
  This is because the extension content (hence the syntax) is stored in the `.olean` file,
  and because `SourceInfo` contains substrings of the `.lean` file
  (which are represented at the whole string + start and end indices),
  keeping the `SourceInfo`s would lead the content of the `.lean` file to be stored in the `.olean`.
  In turn, this means that any change to the `.lean` file (even of a comment)
  would lead to a rebuild of all downstream files.
-/
meta
def withoutSource (stx: Syntax): Syntax :=
  stx.rewriteBottomUp fun
    | .ident _ _ val _ => (mkIdent val).raw
    | other => other.setInfo .none

/--
  Rewrite the SourceInfo of `stx` to locate it at the same position as `ref`.
  This makes errors stemming from `stx` to be located at the position of `ref`.
  In practice, `ref` is a `...L`,
  hence this function makes
  errors stemming from the content of `L` (i.e. from `stx`)
  to be located at `...L` (i.e. at `ref`).
-/
meta
def withSourceAt (ref: Syntax) (stx: Syntax): Syntax :=
  stx.rewriteBottomUp (·.setInfo (.fromRef ref))

/--
  Replaces each `...L` by the the syntax of parts defined by the list `L`.
-/
meta
def expandItems (items: TSyntaxArray ``combine_item): CommandElabM (TSyntaxArray ``combine_part) := do
  let mut parts: TSyntaxArray ``combine_part := #[]
  for item in items do
    match item with
    | `(combine_item| ...$list:ident) =>
      -- using the `...WithInfo` variant enables go-to-definition on `L` to go to its `combine% def`
      let listName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo list
      let some listParts := partListExt.find? (← getEnv) listName
        | throwErrorAt list "`{.ofConstName listName}` is not a list of parts: it must be declared using `combine% def`"
      -- for each part, add the sourceInfo to point to `...L`,
      -- so error messages related to these parts are located at `...L`
      parts := parts ++ listParts.map fun part => ⟨withSourceAt item part⟩
    | `(combine_item| $part:combine_part) =>
      parts := parts.push part
    | _ => throwUnsupportedSyntax
  return parts

/--
  Runs a command `cmd` that declares `id`, and returns the name of the new constant.
-/
meta
def elabDeclaring (id: Ident) (cmd: Syntax): CommandElabM Name := do
  elabCommand cmd
  -- `elabCommand` logs the errors of the command instead of throwing them,
  -- abort if any error has been logged
  if ← MonadLog.hasErrors then
    throwAbortCommand
  resolveGlobalConstNoOverload id

/-- The name of the constant declared by `combine% component`. -/
meta
def componentConstantIdent (component: Ident): Ident :=
  mkIdentFrom component (component.getId ++ `CombineComponent)

/--
  Checks that `id` is a component declared by `combine% component`,
  and enables hover and go-to-definition.
-/
meta
def checkComponentWithInfo (id: Ident): CommandElabM Unit := do
  let name ←
    try
      liftCoreM <| realizeGlobalConstNoOverload (componentConstantIdent id)
    catch _ =>
      throwErrorAt id "unknown component `{id.getId}`: it must be declared using `combine% component`"
  let some mainClass := componentExt.find? (← getEnv) name
    | throwErrorAt id "`{.ofConstName name}` was not declared using `combine% component`"
  addConstInfo id mainClass

/--
  Forgets the macro scopes in `stx`, so that it can be printed as code users can paste.
-/
meta
def withoutMacroScopes (stx: Syntax): Syntax :=
  stx.rewriteBottomUp fun
    | .ident info rawVal val preresolved => .ident info rawVal val.eraseMacroScopes preresolved
    | other => other

/--
  Suggests to replace the syntax of the command `stx` with the syntax in `generated`.
-/
meta
def suggestGenerated (stx: Syntax) (generated: Array Syntax): CommandElabM Unit := do
  let code ← generated.mapM fun cmd => do
    return (← liftCoreM <| PrettyPrinter.ppCommand ⟨withoutMacroScopes cmd⟩).pretty
  liftCoreM <| Meta.Tactic.TryThis.addSuggestion stx ("\n\n".intercalate code.toList : String)

/--
  Helper for `combine% part` and `combine% toplevel`.
  Splices the named lists, then elaborate `combine_one%` for each component.
  If `suggestFor?` is the syntax of a command, suggests to replace it with the generated code.
-/
meta
def elabCombine
  (kind: TSyntax `combine_kind)
  (globalParams: TSyntaxArray ``Lean.Parser.Term.bracketedBinder)
  (components: TSyntaxArray ``combine_component)
  (items: TSyntaxArray ``combine_item)
  (suggestFor?: Option Syntax := none)
  : CommandElabM Unit
:= do
  let sources ← expandItems items
  -- first generate the code of every component
  let mut allGenerated: Array (Syntax × Array Syntax) := #[]
  for component in components do
    let `(combine_component| $id:ident $options:combine_option* $localParams:bracketedBinder*) := component
      | throwUnsupportedSyntax
    checkComponentWithInfo id
    for option in options do
      -- using the `...WithInfo` variant enables hover and go-to-definition on the option
      try
        discard <| liftCoreM <| realizeGlobalConstNoOverloadWithInfo (optionConstantIdent id option)
      catch _ =>
        throwErrorAt option "unknown option `+{optionName option}` for the component `{id.getId}`: it must be declared using `combine% option`"
    let params := globalParams ++ localParams
    -- we first expand the macro, then elaborate it,
    -- so that we can write a nice error message if the macro fails to expand (i.e. when it is not defined),
    -- and so that we can suggest the expanded macro as a "try this" suggestion
    let cmd ← `(command| combine_one% $kind $id:ident $options:combine_option* $params:bracketedBinder* from $sources,*)
    -- use `withRef` so that what the rule generates is located at the component, and so are its errors
    let some expansion ← withRef id <| liftMacroM (expandMacro? cmd)
      | throwErrorAt id "unknown component `{id.getId}`: no rule of `combine_one%` handles it"
    let generated := if expansion.isOfKind nullKind then expansion.getArgs else #[expansion]
    allGenerated := allGenerated.push (cmd, generated)
  -- enable the "try this" suggestion before elaboration, so that it works even if elaboration fails
  if let some stx := suggestFor? then
    suggestGenerated stx (allGenerated.flatMap (·.2))
  -- elaborate the commands
  -- stop at the first command that fails, because the next ones would likely repeat its errors
  for (cmd, generated) in allGenerated do
    for generatedCmd in generated do
      withMacroExpansion cmd generatedCmd <| elabCommand generatedCmd
      if ← MonadLog.hasErrors then
        throwAbortCommand

@[command_elab combinePartCmd]
public meta
def elabCombinePart: CommandElab := fun stx => do
  let `(command| combine% part%$keyword $[$params?* :]? $components,* from $items,*) := stx
    | throwUnsupportedSyntax
  -- use `withRef` to ensure error about `part` is located there
  let kind ← withRef keyword `(combine_kind| part)
  elabCombine kind (params?.getD #[]) components.getElems items.getElems

@[command_elab combinePartSuggestCmd]
public meta
def elabCombinePartSuggest: CommandElab := fun stx => do
  let `(command| combine% part?%$keyword $[$params?* :]? $components,* from $items,*) := stx
    | throwUnsupportedSyntax
  -- use `withRef` to ensure error about `part?` is located there
  let kind ← withRef keyword `(combine_kind| part)
  elabCombine kind (params?.getD #[]) components.getElems items.getElems (suggestFor? := stx)

@[command_elab combineToplevelCmd]
public meta
def elabCombineToplevel: CommandElab := fun stx => do
  let `(command| combine% toplevel%$keyword $components:ident,* from $items,*) := stx
    | throwUnsupportedSyntax
  let components ← components.getElems.mapM fun id => `(combine_component| $id:ident)
  -- use `withRef` to ensure error about `toplevel` is located there
  let kind ← withRef keyword `(combine_kind| toplevel)
  elabCombine kind #[] components items.getElems

@[command_elab combineToplevelSuggestCmd]
public meta
def elabCombineToplevelSuggest: CommandElab := fun stx => do
  let `(command| combine% toplevel?%$keyword $components:ident,* from $items,*) := stx
    | throwUnsupportedSyntax
  let components ← components.getElems.mapM fun id => `(combine_component| $id:ident)
  -- use `withRef` to ensure error about `toplevel?` is located there
  let kind ← withRef keyword `(combine_kind| toplevel)
  elabCombine kind #[] components items.getElems (suggestFor? := stx)

@[command_elab combineComponentCmd]
public meta
def elabCombineComponent: CommandElab := fun stx => do
  let `(command| combine% component $component:ident := $cls:ident) := stx
    | throwUnsupportedSyntax
  let mainClass ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo cls
  -- We declare a constant so that we can use Lean's name resolution.
  -- Because this module is in general imported with `meta import`, we make it a `meta def`.
  let id := componentConstantIdent component
  let name ← elabDeclaring id (← `(command| public meta def $id:ident : DY.Meta.CombineMacro.CombineComponent := {}))
  modifyEnv (componentExt.insert · name mainClass)

@[command_elab combineOptionCmd]
public meta
def elabCombineOption: CommandElab := fun stx => do
  let `(command| $[$doc?:docComment]? combine% option $component:ident $option:combine_option) := stx
    | throwUnsupportedSyntax
  -- We declare a `CombineOption` so that we can use Lean's name resolution, hover, and go-to-definition.
  -- Because this module is in general imported with `meta import`, we make it a `meta def`.
  let id := optionConstantIdent component option
  elabCommand (← `(command| $[$doc?:docComment]? public meta def $id:ident : DY.Meta.CombineMacro.CombineOption := {}))

@[command_elab combineDefCmd]
public meta
def elabCombineDef: CommandElab := fun stx => do
  let `(command| $[$doc?:docComment]? $[$vis?:visibility]? combine% def $list:ident := $items,*) := stx
    | throwUnsupportedSyntax
  let parts ← expandItems items.getElems
  -- We declare a `PartList` so that we can use Lean's name resolution
  -- to deal with namespaces, `open`s, go-to-definition, and "already declared" errors.
  -- Because this module is in general imported with `meta import`, we make it a `meta def`.
  let listCmd ← withRef list `(command| $[$doc?:docComment]? $[$vis?:visibility]? meta def $list:ident : DY.Meta.CombineMacro.PartList := {})
  let listName ← elabDeclaring list listCmd
  modifyEnv (partListExt.insert · listName (parts.map (withoutSource ·.raw)))

/--
  Helper for macros on `combine_fields`,
  which produces `[X.Def] [X has% part1] ... [X has% partn]`.
  The parameter `mainClass` must be the name of `X.Def`,
  and in case `X` can "have" parts (i.e. is not a proof),
  the parameter `has` describes the name `X` and the parts.
-/
public meta
def mkClassFields (mainClass: Name) (has: Option (Name × Syntax.TSepArray ``combine_part ",")): MacroM (TSyntax `combine_fields) := do
  -- located at the component by `getClassFieldsOfComponent` for error messages; hover and go-to-definition are added by `combine% class`
  let mainClass := mkIdentFrom (← getRef) mainClass
  let mainClassField ← `(combine_field| [$mainClass:ident])
  match has with
  | none =>
    `(combine_fields| $mainClassField:combine_field)
  | some (component, parts) =>
    let id := mkIdent component
    let hasFields ← parts.getElems.mapM fun part => do
      let `(combine_part| $part:ident $args*) := part
        | Macro.throwUnsupported
      `(combine_field| [$id:ident has% $part:ident $args*])
    `(combine_fields| $mainClassField:combine_field $hasFields:combine_field*)

meta
def getClassFieldsOfComponent (id: Ident) (parts: TSyntaxArray ``combine_part): CommandElabM (Array Term) := do
  checkComponentWithInfo id
  let parts: Syntax.TSepArray ``combine_part "," := .ofElems parts
  let request ← `(combine_fields| $id:ident from $parts,*)
  let some expansion ← withRef id <| liftMacroM (expandMacro? request)
    | throwErrorAt id "the component `{id.getId}` cannot be used in `combine% class`: no rule of `combine_fields` handles it"
  let `(combine_fields| $[[$types]]*) := expansion
    | throwErrorAt id "the rule of `combine_fields` for the component `{id.getId}` did not give fields"
  return types

/--
  Helper for `combine% class`.
  If `suggestFor?` is some command, suggests to replace it with the generated code.
-/
meta
def elabCombineClassCore
  (doc?: Option (TSyntax ``Lean.Parser.Command.docComment))
  (vis?: Option (TSyntax ``Lean.Parser.Command.visibility))
  (cls: Ident)
  (params: TSyntaxArray ``Lean.Parser.Term.bracketedBinder)
  (parents?: Option (Syntax.TSepArray `term ","))
  (items: TSyntaxArray ``combine_class_item)
  (suggestFor?: Option Syntax := none)
  : CommandElabM Unit
:= do
  let parents :=
    match parents? with
    | none => #[]
    | some parents => parents.getElems

  let mut types: Array Term := #[]
  for item in items do
    match item with
    | `(combine_class_item| [$type:term]) =>
      types := types.push type
    | `(combine_class_item| $components:ident,* from $items,*) =>
      let parts ← expandItems items.getElems
      for component in components.getElems do
        types := types ++ (← getClassFieldsOfComponent component parts)
    | _ => throwUnsupportedSyntax

  let .str _ last := cls.getId.eraseMacroScopes
    | throwErrorAt cls "the name of the class must end with a string"
  let base := last.decapitalize
  let names := types.mapIdx fun i type => mkIdentFrom type (Name.mkSimple s!"{base}{i}")
  let fieldsStx ← (names.zip types).mapM fun (name, type) =>
    `(Lean.Parser.Command.structInstBinder| [$name:ident : $type])
  let parentsStx ← parents.mapM fun parent => `(Lean.Parser.Command.structParent| $parent:term)
  let clsCmd ← if parents.isEmpty
    then `(command| $[$doc?:docComment]? $[$vis?:visibility]? class $cls:ident $params:bracketedBinder* where $fieldsStx:structInstBinder*)
    else `(command| $[$doc?:docComment]? $[$vis?:visibility]? class $cls:ident $params:bracketedBinder* extends $parentsStx,* where $fieldsStx:structInstBinder*)
  let clsFullName ←
    try
      elabDeclaring cls clsCmd
    catch e =>
      -- the class alone is suggested, so that it is there to debug the failure
      if let some stx := suggestFor? then
        suggestGenerated stx #[clsCmd]
      throw e

  let mut generated: Array Syntax := #[clsCmd]
  for name in names do
    -- the name of the projection, without the full namespace in the prefix
    let projShortName := mkIdentFrom name (cls.getId ++ name.getId)
    -- the name of the projection, with the full namespace
    let projFullName := (clsFullName ++ name.getId)
    let attrCmd ← match (← getEnv).find? projFullName with
      | some (.defnInfo _) => `(command| attribute [reducible, scoped instance] $projShortName)
      | _ => `(command| attribute [scoped instance] $projShortName)
    elabCommand attrCmd
    generated := generated.push attrCmd
  if let some stx := suggestFor? then
    suggestGenerated stx generated

@[command_elab combineClassCmd]
public meta
def elabCombineClass: CommandElab := fun stx => do
  let `(command| $[$doc?:docComment]? $[$vis?:visibility]? combine% class $cls:ident $params:bracketedBinder* $[extends $parents?,*]? where $items*) := stx
    | throwUnsupportedSyntax
  elabCombineClassCore doc? vis? cls params parents? items

@[command_elab combineClassSuggestCmd]
public meta
def elabCombineClassSuggest: CommandElab := fun stx => do
  let `(command| $[$doc?:docComment]? $[$vis?:visibility]? combine% class? $cls:ident $params:bracketedBinder* $[extends $parents?,*]? where $items*) := stx
    | throwUnsupportedSyntax
  elabCombineClassCore doc? vis? cls params parents? items (suggestFor? := stx)

end DY.Meta.CombineMacro
