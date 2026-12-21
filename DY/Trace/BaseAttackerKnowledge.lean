module

public import DY.Bytes.Basic
public import DY.Trace.Basic
import all DY.Trace.Basic
public meta import DY.Meta.CombineMacro

namespace DY

public
structure Trace.BaseAttackerKnows.Part [Bytes.Def] [ExecTrace.Def] (ExecEntryT: Type) where
  AttackerKnows: ExecTrace → ExecEntryT → Bytes → Prop

public
class Trace.BaseAttackerKnows.Def [Bytes.Def] [ExecTrace.Def] where
  whole: Trace.BaseAttackerKnows.Part ExecTrace.Entry

@[has_suffix TracePart.baseAttackerKnows]
public
class Trace.BaseAttackerKnows.Has
  [Bytes.Def] [ExecTrace.Def]
  [Trace.BaseAttackerKnows.Def]
  {ExecEntryT: Type}
  [ExecTrace.Has ExecEntryT]
  (sub: Trace.BaseAttackerKnows.Part ExecEntryT)
where
  pf: ∀ tr entry b,
    sub.AttackerKnows tr entry b →
    Trace.BaseAttackerKnows.Def.whole.AttackerKnows tr (TraceEntryHas.inj entry) b

public
class Trace.BaseAttackerKnows.HasStep
  [Bytes.Def] [ExecTrace.Def]
  {ExecEntryT1: Type} {ExecEntryT2: semiOutParam Type}
  [ExecTrace.HasStep ExecEntryT1 ExecEntryT2]
  (sub1: Trace.BaseAttackerKnows.Part ExecEntryT1)
  (sub2: semiOutParam (Trace.BaseAttackerKnows.Part ExecEntryT2))
where
  pf: ∀ tr entry b,
    sub1.AttackerKnows tr entry b →
    sub2.AttackerKnows tr (ExecTrace.HasStep.inj entry) b

public
instance instTraceBaseAttackerKnowsHasItself
  [Bytes.Def] [ExecTrace.Def]
  [Trace.BaseAttackerKnows.Def]
  : Trace.BaseAttackerKnows.Has (Trace.BaseAttackerKnows.Def.whole)
where
  pf := by simp [TraceEntryHas.inj]

public
instance instTraceBaseAttackerKnowsHasStep
  [Bytes.Def] [ExecTrace.Def]
  [Trace.BaseAttackerKnows.Def]
  {ExecEntryT1 ExecEntryT2: Type}
  [ExecTrace.HasStep ExecEntryT1 ExecEntryT2]
  [ExecTrace.Has ExecEntryT2]
  (sub1: Trace.BaseAttackerKnows.Part ExecEntryT1)
  (sub2: Trace.BaseAttackerKnows.Part ExecEntryT2)
  [Trace.BaseAttackerKnows.HasStep sub1 sub2]
  [Trace.BaseAttackerKnows.Has sub2]
  : Trace.BaseAttackerKnows.Has sub1
where
  pf := by
    have := Trace.BaseAttackerKnows.HasStep.pf (sub1 := sub1) (sub2 := sub2)
    have := Trace.BaseAttackerKnows.Has.pf (sub := sub2)
    simp [TraceEntryHas.inj]
    grind

public
def Trace.BaseAttackerKnows.combine
  [Bytes.Def] [ExecTrace.Def]
  {n: Nat}
  {Types: Fin n → Type}
  (subs: (id: Fin n) → Trace.BaseAttackerKnows.Part (Types id))
  : Trace.BaseAttackerKnows.Part (ExecTrace.combine Types)
where
  AttackerKnows := fun tr {id, entry} b =>
    (subs id).AttackerKnows tr entry b

public
instance instTraceBaseAttackerKnowsCombineHasStep
  [Bytes.Def] [ExecTrace.Def]
  {n: Nat}
  {Types: Fin n → Type}
  (subs: (id: Fin n) → Trace.BaseAttackerKnows.Part (Types id))
  (id: Fin n)
  : Trace.BaseAttackerKnows.HasStep (subs id) (Trace.BaseAttackerKnows.combine subs)
where
  pf := by
    simp [ExecTrace.HasStep.inj, Trace.BaseAttackerKnows.combine]

public
def Trace.BaseAttackerKnows
  [Bytes.Def] [ExecTrace.Def] [Trace.BaseAttackerKnows.Def]
  (tr: ExecTrace) (b: Bytes)
  : Prop
:=
  ∃ i h_i, Trace.BaseAttackerKnows.Def.whole.AttackerKnows (tr.prefix i) (tr.at i h_i) b

public
theorem Trace.BaseAttackerKnows.mono
  [Bytes.Def] [ExecTrace.Def] [Trace.BaseAttackerKnows.Def]
  (b: Bytes) (tr1 tr2: ExecTrace)
  : tr1 ≤ tr2 →
    Trace.BaseAttackerKnows tr1 b →
    Trace.BaseAttackerKnows tr2 b
:= by
  grind [Trace.BaseAttackerKnows]

grind_pattern Trace.BaseAttackerKnows.mono => tr1 ≤ tr2, Trace.BaseAttackerKnows tr1 b

public
theorem Trace.BaseAttackerKnows.intro
  [Bytes.Def] [ExecTrace.Def] [Trace.BaseAttackerKnows.Def]
  {ExecEntryT: Type}
  [ExecTrace.Has ExecEntryT]
  (sub: Trace.BaseAttackerKnows.Part ExecEntryT)
  [Trace.BaseAttackerKnows.Has sub]
  (tr: ExecTrace) (entry: ExecEntryT) (b: Bytes)
  (time: Nat)
  : tr.at? time = some entry →
    sub.AttackerKnows (tr.prefix time) entry b →
    Trace.BaseAttackerKnows tr b
:= by
  dsimp only [Trace.BaseAttackerKnows]
  simp only [Trace.at?_eq_some_iff]
  have := Trace.BaseAttackerKnows.Has.pf (sub := sub) (tr.prefix time) entry b
  grind

combine% component Trace.BaseAttackerKnows := Trace.BaseAttackerKnows.Def

namespace Meta.CombineMacro

macro_rules
  | `(combine_fields| Trace.BaseAttackerKnows from $parts,*) => do
    mkClassFields ``Trace.BaseAttackerKnows.Def (``Trace.BaseAttackerKnows, parts)

macro_rules
  | `(command| combine_one% $kind Trace.BaseAttackerKnows $_:combine_option* $params:bracketedBinder* from $sources,*) => do
    let toplevel := isToplevel kind
    let baseParams := #[(← `(bracketedBinder| [DY.Bytes.Def])), (← `(bracketedBinder| [DY.ExecTrace.Def]))]
    let params := if toplevel then params else baseParams ++ params
    let sources := sources.getElems

    let combined ← combineExplicit params sources <| .makeSimple {
      name := `TracePart.baseAttackerKnows
      refereeName := `TracePart.Exec
      combineName := ``DY.Trace.BaseAttackerKnows.combine
      outTypeName := ``DY.Trace.BaseAttackerKnows.Part
      isTheorem := false
    }


    let hasStep ← mkHasStep params sources <| .makeSimple {
      name := `TracePart.baseAttackerKnows
      combineName := ``DY.Trace.BaseAttackerKnows.combine
      hasStepName := ``DY.Trace.BaseAttackerKnows.HasStep
    }

    let baseAttStx := Lean.mkIdent `TracePart.baseAttackerKnows
    let topLevelInst ← `(command| public instance: DY.Trace.BaseAttackerKnows.Def where whole := $baseAttStx)
    let topLevelHas ← `(command| public instance: DY.Trace.BaseAttackerKnows.Has $baseAttStx := inferInstanceAs (DY.Trace.BaseAttackerKnows.Has DY.Trace.BaseAttackerKnows.Def.whole))
    let topLevel := if toplevel then #[topLevelInst, topLevelHas] else #[]

    return Lean.mkNullNode (combined ++ hasStep ++ topLevel)

end Meta.CombineMacro

end DY
