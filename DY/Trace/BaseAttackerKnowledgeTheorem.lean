module

public import DY.Bytes.Basic
public import DY.Bytes.Invariants
public import DY.Trace.Basic
public import DY.Trace.Invariant
public import DY.Trace.BaseAttackerKnowledge
import all DY.Trace.Invariant
import all DY.Trace.BaseAttackerKnowledge
public meta import DY.Meta.CombineMacro

namespace DY

public
class Trace.publishable_of_baseAttackerKnows.Part
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Def] [Bytes.Invariants.Def]
  {ExecEntryT: Type}
  (ProofEntryT: Type)
  [ProofTrace.Part ExecEntryT ProofEntryT]
  [Trace.Invariant.Part ProofEntryT]
  [ExecTrace.Has ExecEntryT]
  [ProofTrace.Has ProofEntryT]
  [Trace.Invariant.Has ProofEntryT]
  (att: Trace.BaseAttackerKnows.Part ExecEntryT)
where
  pf: ∀ trBefore (entry: ProofEntryT) (b: Bytes),
    Trace.Invariant.Part.Invariant trBefore entry →
    att.AttackerKnows trBefore.erase (ProofTrace.Part.erase entry) b →
    b.Publishable trBefore -- could also be `b.Publishable (trBefore.append entry)` if needed

public
class Trace.publishable_of_baseAttackerKnows.Proof
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Def] [Bytes.Invariants.Def]
  [Trace.BaseAttackerKnows.Def]
where
  whole: Trace.publishable_of_baseAttackerKnows.Part ProofTrace.Entry Trace.BaseAttackerKnows.Def.whole

public
instance instTracePublishableOfBaseAttackerKnowsPartCombine
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Def] [Bytes.Invariants.Def]
  {n: Nat}
  {ExecTypes: Fin n → Type} {ProofTypes: Fin n → Type}
  [∀ id, ProofTrace.Part (ExecTypes id) (ProofTypes id)]
  [∀ id, Trace.Invariant.Part (ProofTypes id)]
  [ExecTrace.Has (ExecTrace.combine ExecTypes)]
  [ProofTrace.Has (ProofTrace.combine ProofTypes)]
  [Trace.Invariant.Has (ProofTrace.combine ProofTypes)]
  (atts: (id: Fin n) → Trace.BaseAttackerKnows.Part (ExecTypes id))
  [attThms: (id: Fin n) → Trace.publishable_of_baseAttackerKnows.Part (ProofTypes id) (atts id)]
  : Trace.publishable_of_baseAttackerKnows.Part (ProofTrace.combine ProofTypes) (Trace.BaseAttackerKnows.combine atts)
where
  pf := fun trBefore { id, entry } b =>
    (attThms id).pf trBefore entry b

public
theorem Trace.publishable_of_baseAttackerKnows
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Def] [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [Trace.BaseAttackerKnows.Def] [Trace.publishable_of_baseAttackerKnows.Proof]
  (tr: ProofTrace) (b: Bytes)
  : Trace.Invariant tr →
    Trace.BaseAttackerKnows tr.erase b →
    b.Publishable tr
:= by
  dsimp only [Trace.Invariant, Trace.BaseAttackerKnows]
  intro h_inv ⟨ i, h_i, h_att ⟩
  suffices b.Publishable (tr.prefix i) by grind
  refine Trace.publishable_of_baseAttackerKnows.Proof.whole.pf (tr.prefix i) (tr.at i (by grind)) b ?_ ?_
  · grind [ProofTrace.Entry.Invariant]
  · simp_all only [Trace.at_erase, Trace.erase_prefix]
    grind [ProofTrace.Entry.erase]

/--
  Do not automatically add the parameters `[ExecTrace has% ...] [ProofTrace has% ...] [Trace.Invariant has% ...]`.
-/
combine% option Trace.publishable_of_baseAttackerKnows +noAutoHas

/--
  Do not automatically add the parameter `[ExecTrace has% ...]`:
  only `[ProofTrace has% ...] [Trace.Invariant has% ...]` are added.
-/
combine% option Trace.publishable_of_baseAttackerKnows +noAutoExecHas

combine% component Trace.publishable_of_baseAttackerKnows := Trace.publishable_of_baseAttackerKnows.Proof

namespace Meta.CombineMacro

macro_rules
  | `(combine_fields| Trace.publishable_of_baseAttackerKnows from $_,*) => do
    mkClassFields ``Trace.publishable_of_baseAttackerKnows.Proof none

macro_rules
  | `(command| combine_one% $kind Trace.publishable_of_baseAttackerKnows $options:combine_option* $params:bracketedBinder* from $sources,*) => do
    let noAutoHas := hasOption options `noAutoHas
    let noAutoExecHas := hasOption options `noAutoExecHas
    let toplevel := isToplevel kind
    if noAutoHas && noAutoExecHas then
      Lean.Macro.throwError "the options `+noAutoHas` and `+noAutoExecHas` cannot be used together"
    let execStx := Lean.mkIdent `TracePart.Exec
    let proofInternalStx := Lean.mkIdent `TracePart.Proof.internal
    let proofStx := Lean.mkIdent `TracePart.Proof
    let baseAttInternalStx := Lean.mkIdent `TracePart.baseAttackerKnows.internal
    let baseAttStx := Lean.mkIdent `TracePart.baseAttackerKnows

    let baseGlobalInstances := #[
      (← `(bracketedBinder| [DY.ExecTrace.Def])),
      (← `(bracketedBinder| [DY.ProofTrace.Def])),
      (← `(bracketedBinder| [DY.Bytes.Def])),
      (← `(bracketedBinder| [DY.Trace.Invariant.Def])),
      (← `(bracketedBinder| [DY.Bytes.Invariants.Def])),
    ]

    let args := params.flatMap explicitNameOfBracketedBinder
    let execHasParams := #[
      (← `(bracketedBinder| [DY.ExecTrace.Has ($execStx $args*)])),
    ]
    let proofHasParams := #[
      (← `(bracketedBinder| [DY.ProofTrace.Has ($proofStx $args*)])),
      (← `(bracketedBinder| [DY.Trace.Invariant.Has ($proofStx $args*)])),
    ]
    let hasParams :=
      if noAutoHas then #[]
      else if noAutoExecHas then proofHasParams
      else execHasParams ++ proofHasParams

    let params := if toplevel then params else baseGlobalInstances ++ params ++ hasParams

    let sources := sources.getElems

    let combined ← combineTypeclass params sources {
      internalIdStx args id := `(term| DY.Trace.publishable_of_baseAttackerKnows.Part ($proofInternalStx $args* $id) ($baseAttInternalStx $args* $id))
      internalStx name args := do
        let internalProofStx := Lean.mkIdentFrom name (name.getId.modifyBase (. ++ `TracePart.Proof)) (canonical := true)
        let internalBaseAttStx := Lean.mkIdentFrom name (name.getId.modifyBase (. ++ `TracePart.baseAttackerKnows)) (canonical := true)
        `(term| DY.Trace.publishable_of_baseAttackerKnows.Part ($internalProofStx $args*) ($internalBaseAttStx $args*))
      combineStx args := `(term| DY.Trace.publishable_of_baseAttackerKnows.Part (DY.ProofTrace.combine ($proofInternalStx $args*)) (DY.Trace.BaseAttackerKnows.combine ($baseAttInternalStx $args*)))
      finalStx args := `(term| DY.Trace.publishable_of_baseAttackerKnows.Part ($proofStx $args*) ($baseAttStx $args*))
      useInferInstanceAs := false
    }

    let topLevelInst ← `(command| public instance: DY.Trace.publishable_of_baseAttackerKnows.Proof where whole := inferInstanceAs (DY.Trace.publishable_of_baseAttackerKnows.Part $proofStx $baseAttStx))
    let topLevel := if toplevel then #[topLevelInst] else #[]

    return Lean.mkNullNode (combined ++ topLevel)

end Meta.CombineMacro

end DY
