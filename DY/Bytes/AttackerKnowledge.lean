module

public import DY.Misc.Fixpoint
public import DY.Bytes.Basic
public import DY.Trace.Basic
public import DY.Trace.BaseAttackerKnowledge
public meta import DY.Meta.CombineMacro

/-!
# Attacker Knowledge

This module allows to define modularly
the computations that may perform a Dolev-Yao attacker.
-/

namespace DY

variable [Bytes.Def]

/--
  The attacker knowledge is ultimately defined as a fixpoint,
  and `Bytes.AttackerKnows.Part` is a component of this fixpoint computation.

  For example, to say that the attacker is allowed to concatenate bytes,
  we can write:

    -- attacker knows `out` when
    pred p out :=
      ∃ lhs rhs,
        -- `out` is the concatenation of `lhs` and `rhs` and
        out = concat lhs rhs ∧
        p lhs ∧ -- the attacker knows lhs and
        p rhs   -- the attacker knows rhs.

  The `SubF` parameter is not useful in this definition.
  It is only for hygiene, to make sure we don't miss equational theories
  by using `Bytes.AttackerKnows.combine`
-/
public
structure Bytes.AttackerKnows.Part (SubF: Type → Type) where
  Pred: (Bytes → Prop) → Bytes → Prop
  pred_monotone: DY.Fixpoint.Monotone Pred := by
    try simp [Fixpoint.Monotone]
    try grind

public
class Bytes.AttackerKnows.Def where
  whole: Bytes.AttackerKnows.Part Bytes.Functor

public
class Bytes.AttackerKnows.HasStep
  {SubF1: Type → Type}
  {SubF2: semiOutParam (Type → Type)}
  (att1: Bytes.AttackerKnows.Part SubF1)
  (att2: semiOutParam (Bytes.AttackerKnows.Part SubF2))
where
  pf: ∀ p b, att1.Pred p b → att2.Pred p b

@[has_suffix attackerKnows]
public
class Bytes.AttackerKnows.Has
  [Bytes.AttackerKnows.Def]
  {SubF: Type → Type}
  (att: Bytes.AttackerKnows.Part SubF)
where
  pf: ∀ p b, att.Pred p b → Bytes.AttackerKnows.Def.whole.Pred p b

namespace Bytes.AttackerKnows.Def

public
instance
  [Bytes.AttackerKnows.Def]
  : Bytes.AttackerKnows.Has Bytes.AttackerKnows.Def.whole
where
  pf p b := by simp

public
instance
  [Bytes.AttackerKnows.Def]
  {SubF1 SubF2: Type → Type}
  (att1: Bytes.AttackerKnows.Part SubF1)
  (att2: Bytes.AttackerKnows.Part SubF2)
  [inst1: Bytes.AttackerKnows.HasStep att1 att2]
  [inst2: Bytes.AttackerKnows.Has att2]
  : Bytes.AttackerKnows.Has att1
where
  pf p b := by simp_all [inst1.pf, inst2.pf]

end Bytes.AttackerKnows.Def

public
def Bytes.AttackerKnows.combine
  {n: Nat}
  {SubFs: Fin n → Type → Type}
  (atts: ∀ id, Bytes.AttackerKnows.Part (SubFs id))
  : Bytes.AttackerKnows.Part (Bytes.combine SubFs)
where
  Pred := DY.Fixpoint.combine (fun id => (atts id).Pred)
  pred_monotone := DY.Fixpoint.combine_monotone (fun id => (atts id).Pred) (fun id => (atts id).pred_monotone)

public
def Bytes.AttackerKnows.merge
  {n: Nat}
  {SubF: Type → Type}
  (atts: Fin n → Bytes.AttackerKnows.Part SubF)
  : Bytes.AttackerKnows.Part SubF
where
  Pred := DY.Fixpoint.combine (fun id => (atts id).Pred)
  pred_monotone := DY.Fixpoint.combine_monotone (fun id => (atts id).Pred) (fun id => (atts id).pred_monotone)

@[expose]
public
def Bytes.AttackerKnows.Part.ofPred {SubF: Type → Type} (pred: Bytes → Prop): Bytes.AttackerKnows.Part SubF where
  Pred p buf := pred buf

namespace Bytes.AttackerKnows.Def

public
instance
  {n: Nat}
  {SubFs: Fin n → Type → Type}
  (atts: (id: Fin n) → Bytes.AttackerKnows.Part (SubFs id))
  (id: Fin n)
  : Bytes.AttackerKnows.HasStep (atts id) (Bytes.AttackerKnows.combine atts)
where
  pf p b := by
    simp [Bytes.AttackerKnows.combine, Fixpoint.combine]
    intro
    exists id

public
instance
  {n: Nat}
  {SubF: Type → Type}
  (atts: Fin n → Bytes.AttackerKnows.Part SubF)
  (id: Fin n)
  : Bytes.AttackerKnows.HasStep (atts id) (Bytes.AttackerKnows.merge atts)
where
  pf p b := by
    simp [Bytes.AttackerKnows.merge, Fixpoint.combine]
    intro
    exists id

end Bytes.AttackerKnows.Def

def Bytes.AttackerKnows.baseKnowledge [ExecTrace.Def] [Trace.BaseAttackerKnows.Def] (tr: ExecTrace): Bytes.AttackerKnows.Part Bytes.Functor :=
  Bytes.AttackerKnows.Part.ofPred tr.BaseAttackerKnows

def Bytes.AttackerKnows.attackerKnowledge [ExecTrace.Def] [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def] (tr: ExecTrace): Bytes.AttackerKnows.Part Bytes.Functor :=
  Bytes.AttackerKnows.merge (fun (id: Fin 2) =>
    match id with
    | 0 => Bytes.AttackerKnows.Def.whole
    | 1 => baseKnowledge tr
  )

public
def Bytes.AttackerKnows [ExecTrace.Def] [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def] (b: Bytes) (tr: ExecTrace): Prop :=
  Fixpoint.lfp ((Bytes.AttackerKnows.attackerKnowledge tr).Pred) b

theorem Bytes.AttackerKnows.attackerKnowledge.pred_of_operation
  [ExecTrace.Def]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  {SubF: Type → Type}
  (att: Bytes.AttackerKnows.Part SubF)
  [inst: Bytes.AttackerKnows.Has att]
  (p: Bytes → Prop)
  (b: Bytes) (tr: ExecTrace)
  : att.Pred p b → (Bytes.AttackerKnows.attackerKnowledge tr).Pred p b
:= by
  unfold Bytes.AttackerKnows.attackerKnowledge Bytes.AttackerKnows.merge Fixpoint.combine
  have := inst.pf p b
  simp
  grind

theorem Bytes.AttackerKnows.attackerKnowledge.pred_of_base
  [ExecTrace.Def] [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  (p: Bytes → Prop)
  (b: Bytes) (tr: ExecTrace)
  : tr.BaseAttackerKnows b →
    (Bytes.AttackerKnows.attackerKnowledge tr).Pred p b
:= by
  unfold Bytes.AttackerKnows.attackerKnowledge Bytes.AttackerKnows.merge Fixpoint.combine
  intro h
  dsimp only
  refine ⟨ 1, ?_ ⟩
  dsimp only [baseKnowledge, Bytes.AttackerKnows.Part.ofPred]
  exact h

public
theorem Bytes.AttackerKnows.mono
  [ExecTrace.Def] [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  (b: Bytes) (tr1 tr2: ExecTrace)
  : tr1 ≤ tr2 →
    b.AttackerKnows tr1 →
    b.AttackerKnows tr2
:= by
  intro h_le
  apply Fixpoint.lfp_le ((Bytes.AttackerKnows.attackerKnowledge tr1).Pred) ((Bytes.AttackerKnows.attackerKnowledge tr1).pred_monotone)
  simp only [AttackerKnows.attackerKnowledge, Bytes.AttackerKnows.merge, Fixpoint.combine, Fin.exists_fin_two]
  intro b
  intro h; cases h
  · have h2 := Fixpoint.lfp_fix (Bytes.AttackerKnows.attackerKnowledge tr2).Pred (Bytes.AttackerKnows.attackerKnowledge tr2).pred_monotone
    unfold Bytes.AttackerKnows at *
    rewrite [← h2]
    simp_all [AttackerKnows.attackerKnowledge, Bytes.AttackerKnows.merge, Fixpoint.combine]
  · have h0: Trace.BaseAttackerKnows tr2 b := by
      grind [AttackerKnows.baseKnowledge, Bytes.AttackerKnows.Part.ofPred, AttackerKnows.baseKnowledge]
    have h1 := Bytes.AttackerKnows.attackerKnowledge.pred_of_base (Bytes.AttackerKnows · tr2) b tr2 h0
    have h2 := Fixpoint.lfp_fix (Bytes.AttackerKnows.attackerKnowledge tr2).Pred (Bytes.AttackerKnows.attackerKnowledge tr2).pred_monotone
    unfold Bytes.AttackerKnows at *
    simp_all

grind_pattern Bytes.AttackerKnows.mono => tr1 ≤ tr2, b.AttackerKnows tr1

/--
  Main theorem to prove that the attacker knows some particular value
-/
public
theorem Bytes.AttackerKnows.of_operation
  [ExecTrace.Def]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  {SubF: Type → Type}
  (att: Bytes.AttackerKnows.Part SubF)
  [Bytes.AttackerKnows.Has att]
  (b: Bytes) (tr: ExecTrace)
  : att.Pred (Bytes.AttackerKnows · tr) b →
    Bytes.AttackerKnows b tr
:= by
  intro h
  have h1 := Bytes.AttackerKnows.attackerKnowledge.pred_of_operation att (Bytes.AttackerKnows · tr) b tr h
  have h2 := Fixpoint.lfp_fix (Bytes.AttackerKnows.attackerKnowledge tr).Pred (Bytes.AttackerKnows.attackerKnowledge tr).pred_monotone
  unfold Bytes.AttackerKnows at *
  simp_all

public
theorem Bytes.AttackerKnows.of_base
  [ExecTrace.Def] [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  (b: Bytes) (tr: ExecTrace)
  : tr.BaseAttackerKnows b →
    Bytes.AttackerKnows b tr
:= by
  intro h
  have h1 := Bytes.AttackerKnows.attackerKnowledge.pred_of_base (Bytes.AttackerKnows · tr) b tr h
  have h2 := Fixpoint.lfp_fix (Bytes.AttackerKnows.attackerKnowledge tr).Pred (Bytes.AttackerKnows.attackerKnowledge tr).pred_monotone
  unfold Bytes.AttackerKnows at *
  simp_all

/--
  The attacker knowledge `AttackerKnows` is the weakest predicate `P` such that every sub-attacker knowledge predicate `att`,
    att.pred P b
  implies
    P b

  The attacker knowledge satisfies this property: this is the theorem by `Bytes.AttackerKnows.prove`
  The attacker knowledge is the weakest predicate: this is the theorem `Bytes.AttackerKnows.induction`.
  In other words, if a predicate `P` has this property, then `Bytes.AttackerKnows b => P b`

  We can use `Bytes.AttackerKnows.Part.Implies` to modularly prove that a predicate `P` satisfy this property.
-/
@[expose]
public
def Bytes.AttackerKnows.Part.Implies {SubF: Type → Type} (att: Bytes.AttackerKnows.Part SubF) (p: Bytes → Prop): Prop :=
  ∀ b, att.Pred p b → p b

public
theorem Bytes.AttackerKnows.Part.Implies.merge
  {n: Nat}
  {SubF: Type → Type}
  (atts: Fin n → Bytes.AttackerKnows.Part SubF)
  (p: Bytes → Prop)
  (pfs: ∀ id, Bytes.AttackerKnows.Part.Implies (atts id) p)
  : Bytes.AttackerKnows.Part.Implies (Bytes.AttackerKnows.merge atts) p
:= by
  intro b
  simp only [Bytes.AttackerKnows.merge, Fixpoint.combine, forall_exists_index]
  intro id
  exact pfs id b

public
theorem Bytes.AttackerKnows.Part.Implies.combine
  {n: Nat}
  {SubFs: Fin n → Type → Type}
  (atts: ∀ id, Bytes.AttackerKnows.Part (SubFs id))
  (p: Bytes → Prop)
  (pfs: ∀ id, Bytes.AttackerKnows.Part.Implies (atts id) p)
  : Bytes.AttackerKnows.Part.Implies (Bytes.AttackerKnows.combine atts) p
:= by
  intro b
  simp only [Bytes.AttackerKnows.combine, Fixpoint.combine, forall_exists_index]
  intro id
  exact pfs id b

public
theorem Bytes.AttackerKnows.induction
  [ExecTrace.Def]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  (pred: Bytes → Prop)
  (b: Bytes) (tr: ExecTrace)
  (pf1: Bytes.AttackerKnows.Part.Implies Bytes.AttackerKnows.Def.whole pred)
  (pf2: ∀ b, tr.BaseAttackerKnows b → pred b)
  : Bytes.AttackerKnows b tr →
    pred b
:=
  Fixpoint.lfp_le ((Bytes.AttackerKnows.attackerKnowledge tr).Pred) ((Bytes.AttackerKnows.attackerKnowledge tr).pred_monotone) pred (by
    simp only [attackerKnowledge, baseKnowledge, Bytes.AttackerKnows.Part.ofPred, Bytes.AttackerKnows.merge, Fixpoint.combine]
    intro b
    have := pf1 b
    have := pf2 b
    grind
  ) b

/--
  Merge the attacker knowledge corresponding the same `Bytes` constructor.
  Automatically add the parameter `[Bytes has% ...]`, after the other parameters (unless `+noAutoHas` is given).
-/
combine% option Bytes.AttackerKnows +merge

/--
  Do not automatically add the parameter `[Bytes has% ...]`.
  Can only be used with `+merge`.
-/
combine% option Bytes.AttackerKnows +noAutoHas

combine% component Bytes.AttackerKnows := Bytes.AttackerKnows.Def

namespace Meta.CombineMacro

macro_rules
  | `(combine_fields| Bytes.AttackerKnows from $parts,*) => do
    mkClassFields ``Bytes.AttackerKnows.Def (``Bytes.AttackerKnows, parts)

macro_rules
  | `(command| combine_one% $kind Bytes.AttackerKnows $options:combine_option* $params:bracketedBinder* from $sources,*) => do
    if hasOption options `merge then
      expectPart ``Bytes.AttackerKnows kind
      let subfStx := Lean.mkIdent `BytesPart.Functor
      let args := params.flatMap explicitNameOfBracketedBinder
      let hasParams := #[(← `(bracketedBinder| [DY.Bytes.Has ($subfStx $args*)]))]
      let params := #[(← `(bracketedBinder| [DY.Bytes.Def]))] ++ params ++ (if hasOption options `noAutoHas then #[] else hasParams)
      let sources := sources.getElems

      let combined ← combineExplicit params sources {
        name := `attackerKnows
        combineName := ``DY.Bytes.AttackerKnows.merge
        internalOutTypeStx := fun args _ => `(term| DY.Bytes.AttackerKnows.Part ($subfStx $args*))
        outTypeStx := fun args => `(term| DY.Bytes.AttackerKnows.Part ($subfStx $args*))
        isTheorem := false
      }

      let hasStep ← mkHasStep params sources <| .makeSimple {
        name := `attackerKnows
        combineName := ``DY.Bytes.AttackerKnows.merge
        hasStepName := ``DY.Bytes.AttackerKnows.HasStep
      }

      return Lean.mkNullNode (combined ++ hasStep)

    if hasOption options `noAutoHas then
      Lean.Macro.throwError "the option `+noAutoHas` can only be used with `+merge`"
    let toplevel := isToplevel kind
    let baseParams := #[(← `(bracketedBinder| [DY.Bytes.Def]))]
    let params := if toplevel then params else baseParams ++ params
    let sources := sources.getElems

    let combined ← combineExplicit params sources <| .makeSimple {
      name := `attackerKnows
      refereeName := `BytesPart.Functor
      combineName := ``DY.Bytes.AttackerKnows.combine
      outTypeName := ``DY.Bytes.AttackerKnows.Part
      isTheorem := false
    }

    let hasStep ← mkHasStep params sources <| .makeSimple {
      name := `attackerKnows
      combineName := ``DY.Bytes.AttackerKnows.combine
      hasStepName := ``DY.Bytes.AttackerKnows.HasStep
    }

    let attStx := Lean.mkIdent `attackerKnows
    let topLevelInst ← `(command| public instance: DY.Bytes.AttackerKnows.Def where whole := $attStx)
    let topLevelHas ← `(command| public instance: DY.Bytes.AttackerKnows.Has $attStx := inferInstanceAs (DY.Bytes.AttackerKnows.Has DY.Bytes.AttackerKnows.Def.whole))
    let topLevel := if toplevel then #[topLevelInst, topLevelHas] else #[]

    return Lean.mkNullNode (combined ++ hasStep ++ topLevel)

end Meta.CombineMacro

end DY
