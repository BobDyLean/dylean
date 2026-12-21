module

public import DY.Bytes.Basic
public import DY.Bytes.Invariants
public import DY.Bytes.AttackerKnowledge
public import DY.Trace
public meta import DY.Meta.CombineMacro

/-!
# Attacker Knowledge Theorem

This module allows to modularly prove the attacker knowledge theorem:
this is a key theorem in the DyLean methodology,
saying for traces that satisfy the trace invariant,
if the attacker knows a `Bytes`,
then this `Bytes` must be publishable.
-/

namespace DY

variable [Bytes.Def]
variable [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
variable [Bytes.Invariants.Def]

public
class Bytes.publishable_of_attackerKnows.Part {SubF: Type → Type} (att: Bytes.AttackerKnows.Part SubF) where
  pf: ∀ b: Bytes, ∀ tr: ProofTrace, tr.Invariant → att.Pred (·.Publishable tr) b → b.Publishable tr

public
class Bytes.publishable_of_attackerKnows.Proof [Bytes.AttackerKnows.Def] where
  whole: Bytes.publishable_of_attackerKnows.Part (Bytes.AttackerKnows.Def.whole)

section AttackerKnowledgeTheorem

public
instance
  {SubF: Type → Type}
  {n: Nat}
  (atts: Fin n → Bytes.AttackerKnows.Part SubF)
  [pfs: ∀ id, Bytes.publishable_of_attackerKnows.Part (atts id)]
  : Bytes.publishable_of_attackerKnows.Part (Bytes.AttackerKnows.merge atts)
where
  pf := by
    intro b tr h_tr
    apply Bytes.AttackerKnows.Part.Implies.merge
    intro id b
    exact (pfs id).pf b tr h_tr

public
instance
  {n: Nat}
  {SubFs: Fin n → Type → Type}
  (atts: ∀ id, Bytes.AttackerKnows.Part (SubFs id))
  [pfs: ∀ id, Bytes.publishable_of_attackerKnows.Part (atts id)]
  : Bytes.publishable_of_attackerKnows.Part (Bytes.AttackerKnows.combine atts)
where
  pf := by
    intro b tr h_tr
    apply Bytes.AttackerKnows.Part.Implies.combine
    intro id b
    exact (pfs id).pf b tr h_tr

end AttackerKnowledgeTheorem

public
theorem Bytes.publishable_of_attackerKnows
  [Bytes.Invariants.Lawful]
  [Bytes.AttackerKnows.Def] [Trace.BaseAttackerKnows.Def]
  [inst: Bytes.publishable_of_attackerKnows.Proof]
  [Trace.publishable_of_baseAttackerKnows.Proof]
  (b: Bytes) (tr: ProofTrace)
  : tr.Invariant →
    Bytes.AttackerKnows b tr.erase →
    b.Publishable tr
:= by
  intro h_tr
  apply Bytes.AttackerKnows.induction (·.Publishable tr) b tr.erase
  · intro b
    exact inst.whole.pf b tr h_tr
  · intro b
    apply Trace.publishable_of_baseAttackerKnows
    assumption

grind_pattern Bytes.publishable_of_attackerKnows => Bytes.AttackerKnows b tr.erase

/--
  Merge the attacker knowledge theorems corresponding the same `Bytes` constructor.
  Automatically add the parameters `[Bytes has% ...] [Bytes.Invariants has% ...]`, after the other parameters (unless `+noAutoHas` is given).
-/
combine% option Bytes.publishable_of_attackerKnows +merge

/--
  Do not automatically add the parameters `[Bytes has% ...] [Bytes.Invariants has% ...]`.
  Can only be used with `+merge`.
-/
combine% option Bytes.publishable_of_attackerKnows +noAutoHas

combine% component Bytes.publishable_of_attackerKnows := Bytes.publishable_of_attackerKnows.Proof

namespace Meta.CombineMacro

macro_rules
  | `(combine_fields| Bytes.publishable_of_attackerKnows from $_,*) => do
    mkClassFields ``Bytes.publishable_of_attackerKnows.Proof none

macro_rules
  | `(command| combine_one% $kind Bytes.publishable_of_attackerKnows $options:combine_option* $params:bracketedBinder* from $sources,*) => do
    if hasOption options `merge then
      expectPart ``Bytes.publishable_of_attackerKnows kind
      let baseGlobalInstances := #[
        (← `(bracketedBinder| [DY.Bytes.Def])),
        (← `(bracketedBinder| [DY.ExecTrace.Def])),
        (← `(bracketedBinder| [DY.ProofTrace.Def])),
        (← `(bracketedBinder| [DY.Trace.Invariant.Def])),
        (← `(bracketedBinder| [DY.Bytes.Invariants.Def])),
      ]
      let subfStx := Lean.mkIdent `BytesPart.Functor
      let invariantsStx := Lean.mkIdent `BytesPart.invariants
      let args := params.flatMap explicitNameOfBracketedBinder
      let hasParams := #[
        (← `(bracketedBinder| [DY.Bytes.Has ($subfStx $args*)])),
        (← `(bracketedBinder| [DY.Bytes.Invariants.Has ($invariantsStx $args*)])),
      ]
      let params := baseGlobalInstances ++ params ++ (if hasOption options `noAutoHas then #[] else hasParams)
      let sources := sources.getElems

      let combined ← combineTypeclass params sources <| .makeSimple {
        refereeName := `attackerKnows
        combineName := ``DY.Bytes.AttackerKnows.merge
        outTypeName := ``DY.Bytes.publishable_of_attackerKnows.Part
      }

      return Lean.mkNullNode (combined)

    if hasOption options `noAutoHas then
      Lean.Macro.throwError "the option `+noAutoHas` can only be used with `+merge`"
    let toplevel := isToplevel kind
    let baseGlobalInstances := #[
      (← `(bracketedBinder| [DY.Bytes.Def])),
      (← `(bracketedBinder| [DY.ExecTrace.Def])),
      (← `(bracketedBinder| [DY.ProofTrace.Def])),
      (← `(bracketedBinder| [DY.Trace.Invariant.Def])),
      (← `(bracketedBinder| [DY.Bytes.Invariants.Def])),
    ]
    let params := if toplevel then params else baseGlobalInstances ++ params
    let sources := sources.getElems

    let combined ← combineTypeclass params sources <| .makeSimple {
      refereeName := `attackerKnows
      combineName := ``DY.Bytes.AttackerKnows.combine
      outTypeName := ``DY.Bytes.publishable_of_attackerKnows.Part
    }

    let attStx := Lean.mkIdent `attackerKnows
    let topLevelInst ← `(command| public instance: DY.Bytes.publishable_of_attackerKnows.Proof where whole := inferInstanceAs (DY.Bytes.publishable_of_attackerKnows.Part $attStx))
    let topLevel := if toplevel then #[topLevelInst] else #[]

    return Lean.mkNullNode (combined ++ topLevel)

end Meta.CombineMacro

end DY
