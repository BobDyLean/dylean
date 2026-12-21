module

meta import DY.Trace.Grind
public meta import DY.Meta.CombineMacro
public meta import DY.Meta.HasElaborator

namespace DY

/-! ## Generic trace definition -/

public
structure Trace (α: Type) where
  toArray: Array α

public
def Trace.empty {α: Type}: Trace α :=
  ⟨ #[] ⟩

public
instance {α: Type}: LE (Trace α) where
  le tr1 tr2 :=
    tr1.toArray = tr2.toArray.take tr1.toArray.size

@[refl]
public
theorem Trace.le_refl
  {α: Type}
  (tr: Trace α)
  : tr ≤ tr
:= by
  cases tr
  dsimp only [LE.le]
  grind

grind_pattern Trace.le_refl => tr ≤ tr

public
theorem Trace.le_trans
  {α: Type}
  (tr1 tr2 tr3: Trace α)
  : tr1 ≤ tr2 → tr2 ≤ tr3 → tr1 ≤ tr3
:= by
  cases tr1; cases tr2; cases tr3
  dsimp only [LE.le]
  grind

public
class TraceEntryHas (EntryT: Type) (α: Type) where
  inj: EntryT → α
  proj: α → Option EntryT
  proj_eq_some_iff_eq_inj: ∀ x y, (proj x = some y) = (x = inj y)

public
def Trace.append
  {EntryT α: Type} [TraceEntryHas EntryT α]
  (tr: Trace α) (entry: EntryT)
  : Trace α
:=
  ⟨ tr.toArray.push (TraceEntryHas.inj entry) ⟩

public
theorem Trace.le_append
  {EntryT α: Type} [TraceEntryHas EntryT α]
  (tr: Trace α) (entry: EntryT)
  : tr ≤ tr.append entry
:= by
  cases tr
  dsimp only [LE.le, Trace.append]
  grind

public
def Trace.length {α: Type} (tr: Trace α) : Nat :=
  tr.toArray.size

public
theorem Trace.length.mono
  {α: Type} (tr1 tr2: Trace α)
  : tr1 ≤ tr2 →
    tr1.length ≤ tr2.length
:= by
  cases tr1; cases tr2
  dsimp only [LE.le, Trace.length]
  grind

grind_pattern Trace.length.mono => tr1 ≤ tr2, tr1.length

public
theorem Trace.length_append
  {EntryT α: Type} [TraceEntryHas EntryT α]
  (tr: Trace α) (entry: EntryT)
  : (tr.append entry).length = tr.length + 1
:= by
  cases tr
  dsimp only [Trace.append, Trace.length]
  grind

grind_pattern Trace.length_append => (tr.append entry).length

public
def Trace.prefix {α: Type} (tr: Trace α) (i: Nat): Trace α :=
  ⟨ tr.toArray.take i ⟩

public
theorem Trace.length_prefix
  {α: Type}
  (tr: Trace α) (i: Nat)
  : (tr.prefix i).length = min tr.length i
:= by
  cases tr
  dsimp only [Trace.prefix, Trace.length]
  grind

grind_pattern Trace.length_prefix => (tr.prefix i).length

public
theorem Trace.prefix_le
  {α: Type}
  (tr: Trace α) (i: Nat)
  : tr.prefix i ≤ tr
:= by
  cases tr
  dsimp only [Trace.prefix, LE.le]
  grind

grind_pattern Trace.prefix_le => tr.prefix i

public
theorem Trace.prefix.mono_index
  {α: Type}
  (tr: Trace α) (i1 i2: Nat)
  : i1 ≤ i2 →
    tr.prefix i1 ≤ tr.prefix i2
:= by
  cases tr
  dsimp only [Trace.prefix, LE.le]
  grind

grind_pattern Trace.prefix.mono_index => tr.prefix i1 ≤ tr.prefix i2

@[simp, grind =]
public
theorem Trace.prefix_length
  {α: Type}
  (tr: Trace α)
  : tr.prefix tr.length = tr
:= by
  cases tr
  dsimp only [Trace.prefix, Trace.length]
  simp

public
theorem Trace.prefix_of_length_le
  {α: Type}
  (tr: Trace α) (i: Nat)
  : tr.length ≤ i →
    tr.prefix i = tr
:= by
  cases tr
  dsimp only [Trace.prefix, Trace.length, LE.le]
  simp
  grind

public
theorem Trace.prefix_length_of_le
  {α: Type}
  (tr1 tr2: Trace α)
  : tr1 ≤ tr2 →
    tr2.prefix (tr1.length) = tr1
:= by
  cases tr1; cases tr2
  dsimp only [Trace.prefix, Trace.length, LE.le]
  grind

grind_pattern Trace.prefix_length_of_le => tr1 ≤ tr2, tr2.prefix (tr1.length)

public
theorem Trace.prefix_eq_prefix_of_le
  {α: Type}
  (tr1 tr2: Trace α)
  (i: Nat)
  : tr1 ≤ tr2 →
    i ≤ tr1.length →
    tr1.prefix i = tr2.prefix i
:= by
  cases tr1; cases tr2
  dsimp only [Trace.prefix, Trace.length, LE.le]
  grind

grind_pattern Trace.prefix_eq_prefix_of_le => tr1 ≤ tr2, tr1.prefix i, tr2.prefix i

public
theorem Trace.prefix.mono_trace
  {α: Type}
  (tr1 tr2: Trace α) (i: Nat)
  : tr1 ≤ tr2 →
    tr1.prefix i ≤ tr2.prefix i
:= by
  cases tr1; cases tr2
  dsimp only [Trace.prefix, LE.le]
  grind

grind_pattern Trace.prefix.mono_trace => tr1 ≤ tr2, tr1.prefix i, tr2.prefix i

public
theorem Trace.prefix_append
  {EntryT α: Type} [TraceEntryHas EntryT α]
  (tr: Trace α) (entry: EntryT)
  (i: Nat) (h_i: i ≤ tr.length)
  : (tr.append entry).prefix i = tr.prefix i
:= by
  revert h_i
  cases tr
  dsimp only [Trace.prefix, Trace.append, Trace.length]
  grind

public
def Trace.at {α: Type} (tr: Trace α) (i: Nat) (h_i: i < tr.length): α :=
  tr.toArray[i]

public
theorem Trace.at.mono
  {α: Type} (tr1 tr2: Trace α) (i: Nat) (h_i: i < tr1.length)
  (h_le: tr1 ≤ tr2)
  : tr1.at i h_i = tr2.at i (by grind)
:= by
  revert h_i h_le
  cases tr1; cases tr2
  dsimp only [Trace.at, Trace.length, LE.le]
  grind

grind_pattern Trace.at.mono => tr1 ≤ tr2, tr1.at i h_i
grind_pattern [grind_mono] Trace.at.mono => tr1 ≤ tr2, tr1.at i h_i

@[expose]
public
def Trace.at?
  {EntryT α: Type} [TraceEntryHas EntryT α]
  (tr: Trace α) (i: Nat)
  : Option EntryT
:=
  if h_i: i < tr.length then
    TraceEntryHas.proj (tr.at i h_i)
  else
    none

public
theorem Trace.at?.mono
  {EntryT α: Type} [TraceEntryHas EntryT α]
  (tr1 tr2: Trace α) (i: Nat)
  : tr1 ≤ tr2 →
    match (tr1.at? i: Option EntryT) with
    | some res => tr2.at? i = some res
    | none => True
:= by
  simp only [Trace.at?]
  grind

grind_pattern Trace.at?.mono => tr1 ≤ tr2, tr1.at? (EntryT := EntryT) i
grind_pattern [grind_mono] Trace.at?.mono => tr1 ≤ tr2, tr1.at? (EntryT := EntryT) i

public
theorem Trace.at?_append_length
  {EntryT α: Type} [TraceEntryHas EntryT α]
  (tr: Trace α) (entry: EntryT)
  : (tr.append entry).at? tr.length = some entry
:= by
  grind [Trace.append, Trace.at?, Trace.at, Trace.length, TraceEntryHas.proj_eq_some_iff_eq_inj]

public
theorem Trace.at?_eq_some_iff
  {EntryT α: Type} [TraceEntryHas EntryT α]
  (tr: Trace α) (i: Nat) (entry: EntryT)
  : (tr.at? i = some entry) = (∃ h_i: i < tr.length, tr.at i h_i = TraceEntryHas.inj entry)
:= by
  grind [Trace.at?, TraceEntryHas.proj_eq_some_iff_eq_inj]

public
theorem Trace.lt_length_of_at?_eq_some
  {EntryT α: Type} [TraceEntryHas EntryT α]
  (tr: Trace α) (i: Nat)
  : match (tr.at? i: Option EntryT) with
    | some _ => i < tr.length
    | none => True
:= by
  grind [Trace.at?]

grind_pattern Trace.lt_length_of_at?_eq_some => (tr.at? i: Option EntryT)

/-! ## Execution trace -/

public
class ExecTrace.Def where
  whole: Type

@[expose]
public
def ExecTrace.Entry [ExecTrace.Def] := ExecTrace.Def.whole

public
abbrev ExecTrace [ExecTrace.Def] := Trace ExecTrace.Entry

@[has_suffix TracePart.Exec]
public
class ExecTrace.Has [ExecTrace.Def] (ExecEntryT: Type)
  extends TraceEntryHas ExecEntryT ExecTrace.Entry

public
class ExecTrace.HasStep (ExecEntryT1: Type) (ExecEntryT2: semiOutParam Type) where
  inj: ExecEntryT1 → ExecEntryT2
  proj: ExecEntryT2 → Option ExecEntryT1
  proj_eq_some_iff_eq_inj: ∀ x y, (proj x = some y) = (x = inj y)

public
instance instExecTraceHasItself [ExecTrace.Def]: ExecTrace.Has ExecTrace.Entry where
  inj x := x
  proj x := some x
  proj_eq_some_iff_eq_inj := by grind

public
instance instExecTraceHasStep
  [ExecTrace.Def]
  (ExecEntryT1 ExecEntryT2: Type)
  [ExecTrace.HasStep ExecEntryT1 ExecEntryT2]
  [ExecTrace.Has ExecEntryT2]
  : ExecTrace.Has ExecEntryT1
where
  inj x := TraceEntryHas.inj (ExecTrace.HasStep.inj (ExecEntryT2 := ExecEntryT2) x)
  proj x :=
    match TraceEntryHas.proj (EntryT := ExecEntryT2) x with
    | none => none
    | some y => ExecTrace.HasStep.proj y
  proj_eq_some_iff_eq_inj x y := by
    have := TraceEntryHas.proj_eq_some_iff_eq_inj (EntryT := ExecEntryT2) x
    have := ExecTrace.HasStep.proj_eq_some_iff_eq_inj (ExecEntryT1 := ExecEntryT1) (ExecEntryT2 := ExecEntryT2)
    grind

public
instance [ExecTrace.Def] (ExecEntryT: Type) [inst: ExecTrace.Has ExecEntryT]: TraceEntryHas ExecEntryT ExecTrace.Entry where
  inj := inst.inj
  proj := inst.proj
  proj_eq_some_iff_eq_inj := inst.proj_eq_some_iff_eq_inj

@[grind inj]
public
theorem TraceEntryHas.inj_injective
  (EntryT: Type) (α: Type)
  [TraceEntryHas EntryT α]
  : Function.Injective (TraceEntryHas.inj (EntryT := EntryT) (α := α))
:= by
  intro x1 x2
  have := TraceEntryHas.proj_eq_some_iff_eq_inj (EntryT := EntryT) (α := α) (TraceEntryHas.inj x1) x1
  have := TraceEntryHas.proj_eq_some_iff_eq_inj (EntryT := EntryT) (α := α) (TraceEntryHas.inj x2) x2
  grind

public
structure ExecTrace.combine {n: Nat} (ExecTypes: Fin n → Type): Type where
  id: Fin n
  entry: ExecTypes id

public
instance instExecTraceCombineHasStep
  {n: Nat}
  (Types: Fin n → Type)
  (id: Fin n)
  : ExecTrace.HasStep (Types id) (ExecTrace.combine Types) where
  inj entry := { id, entry }
  proj entry :=
    if h: entry.id = id then
      some (h ▸ entry.entry)
    else
      none
  proj_eq_some_iff_eq_inj x y := by
    cases x
    grind

combine% component ExecTrace := ExecTrace.Def

namespace Meta.CombineMacro

macro_rules
  | `(combine_fields| ExecTrace from $parts,*) => do
    mkClassFields ``ExecTrace.Def (``ExecTrace, parts)

macro_rules
  | `(command| combine_one% $kind ExecTrace $_:combine_option* $params:bracketedBinder* from $sources,*) => do
    let toplevel := isToplevel kind
    let sources := sources.getElems

    let combined ← combineExplicit params sources {
      name := `TracePart.Exec
      combineName := ``DY.ExecTrace.combine
      internalOutTypeStx := fun _ _ => `(term| Type)
      outTypeStx := fun _ => `(term| Type)
      isTheorem := false
    }

    let hasStep ← mkHasStep params sources <| .makeSimple {
      name := `TracePart.Exec
      combineName := ``DY.ExecTrace.combine
      hasStepName := ``DY.ExecTrace.HasStep
    }

    let execInternalStx := Lean.mkIdent `TracePart.Exec.internal
    let execStx := Lean.mkIdent `TracePart.Exec
    let topLevelInst ← `(command| public instance: DY.ExecTrace.Def where whole := $execStx)
    let topLevelHas ← `(command| public instance: DY.ExecTrace.Has $execStx := inferInstanceAs (DY.ExecTrace.Has DY.ExecTrace.Entry))
    let topLevel := if toplevel then #[topLevelInst, topLevelHas] else #[]

    let hasCombine ← mkHasCombine params {
      hasCombineStx args := `(term| DY.ExecTrace.Has (DY.ExecTrace.combine ($execInternalStx $args*)))
      hasStx args := `(term| DY.ExecTrace.Has ($execStx $args*))
    }
    let hasCombine := if toplevel then hasCombine else #[]

    return Lean.mkNullNode (combined ++ hasStep ++ topLevel ++ hasCombine)

end Meta.CombineMacro

end DY
