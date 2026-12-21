module

public import DY.Trace
public import DY.Bytes
public import DY.EquationalTheory.Literal
public import DY.EquationalTheory.Concat
public import DY.EquationalTheory.Hash
public import DY.Actions.Network
public import DY.Actions.Random
public import DY.Actions.ProtocolEvent

namespace DY.Tests.CombineMacro

/-- A typeclass with no instance, used for the parameters and the plain fields of the tests. -/
public class Hypothesis (n: Nat): Prop

/-! ## `combine% def`: named lists -/

combine% def Small := Literal, Concat

-- a list can be defined from other lists, mixed with plain parts
combine% def BytesParts := ...Small, Hash

-- multi-line, with a trailing comma
combine% def TraceParts :=
  Network,
  Random,

-- the name of a list is a constant
/-- info: DY.Tests.CombineMacro.BytesParts : Meta.CombineMacro.PartList -/
#guard_msgs in
#check BytesParts

/-- error: private declaration `DY.Tests.CombineMacro.Small` has already been declared -/
#guard_msgs in
combine% def Small := Hash

-- a list can take a docstring and a visibility
/-- A documented list. -/
public combine% def Documented := ...Small

/-! ### Name resolution -/

namespace Lists

combine% def Inner := Literal, Concat

-- the name of a list can be dotted; a list of the current namespace is found
combine% def Sub.Dotted := ...Inner, Hash

end Lists

/-- info: DY.Tests.CombineMacro.Lists.Sub.Dotted : Meta.CombineMacro.PartList -/
#guard_msgs in
#check Lists.Sub.Dotted

-- a list of another namespace is not found by its short name
/-- error: Unknown constant `Inner` -/
#guard_msgs in
combine% def NotVisible := ...Inner

-- qualified name
namespace Qualified
combine% part Bytes from ...Lists.Sub.Dotted
example [Bytes.Def] [Bytes has% Qualified]: Bytes has% Hash := inferInstance
end Qualified

-- `open`
namespace Opened
open Lists
combine% part Bytes from ...Sub.Dotted
example [Bytes.Def] [Bytes has% Opened]: Bytes has% Hash := inferInstance
end Opened

-- a list of a parent namespace is found
namespace Lists.Nested
combine% part Bytes from ...Inner
example [Bytes.Def] [Bytes has% Nested]: Bytes has% Concat := inferInstance
end Lists.Nested

/-! ## `combine% part` -/

namespace Part

-- plain parts and spliced lists can be mixed; the components accept a trailing comma
combine% part
  Bytes,
  Bytes.length,
from ...Small, Hash

example [Bytes.Def] [Bytes has% Part]: Bytes has% Concat := inferInstance
example [Bytes.Def] [Bytes has% Part]: Bytes has% Hash := inferInstance

combine% part [Bytes.Def] : ExecTrace from ...TraceParts

/-- info: @TracePart.Exec : [Bytes.Def] → Type -/
#guard_msgs in
#check @TracePart.Exec

-- hypotheses of the command come before those written after the component
combine% part [Hypothesis 0] : Trace.BaseAttackerKnows [Hypothesis 1] from ...TraceParts

/--
info: @TracePart.baseAttackerKnows : [inst : Bytes.Def] →
  [inst_1 : ExecTrace.Def] → [Hypothesis 0] → [Hypothesis 1] → Trace.BaseAttackerKnows.Part TracePart.Exec
-/
#guard_msgs in
#check @TracePart.baseAttackerKnows

end Part

/-! ## `combine% class` -/

combine% class HasTestBytes where
  Bytes, Bytes.length, from ...BytesParts
  -- plain fields
  [Hypothesis 0]
  [(Hypothesis 1)]

-- A definition gives `D.Def` and one `D has% P` per part.
example [HasTestBytes]: Bytes.Def := inferInstance
example [HasTestBytes]: Bytes has% Literal := inferInstance
example [HasTestBytes]: Bytes has% Concat := inferInstance
example [HasTestBytes]: Bytes has% Hash := inferInstance
example [HasTestBytes]: Bytes.length.Def := inferInstance
example [HasTestBytes]: Bytes.length has% Literal := inferInstance
example [HasTestBytes]: Bytes.length has% Concat := inferInstance
example [HasTestBytes]: Bytes.length has% Hash := inferInstance
example [HasTestBytes]: Hypothesis 0 := inferInstance
example [HasTestBytes]: Hypothesis 1 := inferInstance

combine% class HasTestTrace extends HasTestBytes where
  ExecTrace, Trace.BaseAttackerKnows from ...TraceParts
  [Hypothesis 2]

example [HasTestTrace]: HasTestBytes := inferInstance
example [HasTestTrace]: ExecTrace.Def := inferInstance
example [HasTestTrace]: ExecTrace has% Network := inferInstance
example [HasTestTrace]: ExecTrace has% Random := inferInstance
example [HasTestTrace]: Trace.BaseAttackerKnows.Def := inferInstance
example [HasTestTrace]: Trace.BaseAttackerKnows has% Network := inferInstance
example [HasTestTrace]: Trace.BaseAttackerKnows has% Random := inferInstance
example [HasTestTrace]: Hypothesis 2 := inferInstance

combine% class HasTestProofTrace extends HasTestTrace where
  ProofTrace from ...TraceParts

example [HasTestProofTrace]: HasTestTrace := inferInstance
example [HasTestProofTrace]: ProofTrace.Def := inferInstance
example [HasTestProofTrace]: ProofTrace has% Network := inferInstance
example [HasTestProofTrace]: ProofTrace has% Random := inferInstance

-- A theorem gives a single field: `T.Proof`, or `T` when it is itself a class.
-- A phrase can also be written over several lines.
combine% class HasTestInvariants extends HasTestProofTrace where
  Bytes.Invariants, Bytes.Invariants.Lawful from ...BytesParts
  Trace.Invariant, Trace.publishable_of_baseAttackerKnows from
    Network,
    Random

example [HasTestInvariants]: HasTestProofTrace := inferInstance
example [HasTestInvariants]: Bytes.Invariants.Def := inferInstance
example [HasTestInvariants]: Bytes.Invariants has% Literal := inferInstance
example [HasTestInvariants]: Bytes.Invariants has% Concat := inferInstance
example [HasTestInvariants]: Bytes.Invariants has% Hash := inferInstance
example [HasTestInvariants]: Bytes.Invariants.Lawful := inferInstance -- no `has%`
example [HasTestInvariants]: Trace.Invariant.Def := inferInstance
example [HasTestInvariants]: Trace.Invariant has% Network := inferInstance
example [HasTestInvariants]: Trace.Invariant has% Random := inferInstance
example [HasTestInvariants]: Trace.publishable_of_baseAttackerKnows.Proof := inferInstance -- no `has%`

/-! ### Parameters -/

-- A class can take parameters.
public structure LayerConfig where
  size: Nat

public structure LayerEvent (config: LayerConfig) where
  value: Fin (config.size + 1)

combine% class HasLayerExecTrace (config: outParam LayerConfig) where
  ExecTrace from Random, ProtocolEvent (LayerEvent config)

example  [HasLayerExecTrace config]: ExecTrace has% Random := inferInstance -- does not mention `config`
example [HasLayerExecTrace config]: ExecTrace has% ProtocolEvent (LayerEvent config) := inferInstance

-- The parents can take arguments.
combine% class HasUpperLayerExecTrace (config: outParam LayerConfig) extends HasLayerExecTrace config where
  [Bytes.Def]
  [ExecTrace has% Network]

example [HasUpperLayerExecTrace config]: ExecTrace has% Network := inferInstance
example [HasUpperLayerExecTrace config]: ExecTrace has% Random := inferInstance
example [HasUpperLayerExecTrace config]: ExecTrace has% ProtocolEvent (LayerEvent config) := inferInstance

/-! ## `combine% part?` -/

namespace Suggest

-- `part?` does what `part` does, and suggests the generated code as a replacement
/--
info: Try this:
  [apply] @[expose]
  public def BytesPart.Functor.internal : (id : Fin 2) → Type → Type := fun
    | 0 => Literal.BytesPart.Functor
    | 1 => Hash.BytesPart.Functor
    | ⟨_ + 2, _⟩ => False.elim (by grind)

  @[expose, instance_reducible]
  public def BytesPart.Functor : Type → Type :=
    DY.Bytes.combine (BytesPart.Functor.internal)

  public instance : ∀ id, DY.Bytes.Part (BytesPart.Functor.internal id)
    | 0 => inferInstanceAs (DY.Bytes.Part (Literal.BytesPart.Functor))
    | 1 => inferInstanceAs (DY.Bytes.Part (Hash.BytesPart.Functor))
    | ⟨_ + 2, _⟩ => False.elim (by grind)

  public instance : DY.Bytes.Part (BytesPart.Functor) :=
    inferInstanceAs (DY.Bytes.Part (DY.Bytes.combine (BytesPart.Functor.internal)))

  public instance : DY.Bytes.HasStep (Literal.BytesPart.Functor) (BytesPart.Functor) :=
    inferInstanceAs (DY.Bytes.HasStep (BytesPart.Functor.internal 0) (DY.Bytes.combine (BytesPart.Functor.internal)))

  public instance : DY.Bytes.HasStep (Hash.BytesPart.Functor) (BytesPart.Functor) :=
    inferInstanceAs (DY.Bytes.HasStep (BytesPart.Functor.internal 1) (DY.Bytes.combine (BytesPart.Functor.internal)))
-/
#guard_msgs (whitespace := lax) in
combine% part? Bytes from Literal, Hash

example [Bytes.Def] [Bytes has% Suggest]: Bytes has% Literal := inferInstance
example [Bytes.Def] [Bytes has% Suggest]: Bytes has% Hash := inferInstance

end Suggest

namespace SuggestToplevel

/--
info: Try this:
  [apply] @[expose]
  public def BytesPart.Functor.internal : (id : Fin 2) → Type → Type := fun
    | 0 => Literal.BytesPart.Functor
    | 1 => Hash.BytesPart.Functor
    | ⟨_ + 2, _⟩ => False.elim (by grind)

  @[expose, instance_reducible]
  public def BytesPart.Functor : Type → Type :=
    DY.Bytes.combine (BytesPart.Functor.internal)

  public instance : ∀ id, DY.Bytes.Part (BytesPart.Functor.internal id)
    | 0 => inferInstanceAs (DY.Bytes.Part (Literal.BytesPart.Functor))
    | 1 => inferInstanceAs (DY.Bytes.Part (Hash.BytesPart.Functor))
    | ⟨_ + 2, _⟩ => False.elim (by grind)

  public instance : DY.Bytes.Part (BytesPart.Functor) :=
    inferInstanceAs (DY.Bytes.Part (DY.Bytes.combine (BytesPart.Functor.internal)))

  public instance : DY.Bytes.HasStep (Literal.BytesPart.Functor) (BytesPart.Functor) :=
    inferInstanceAs (DY.Bytes.HasStep (BytesPart.Functor.internal 0) (DY.Bytes.combine (BytesPart.Functor.internal)))

  public instance : DY.Bytes.HasStep (Hash.BytesPart.Functor) (BytesPart.Functor) :=
    inferInstanceAs (DY.Bytes.HasStep (BytesPart.Functor.internal 1) (DY.Bytes.combine (BytesPart.Functor.internal)))

  public instance : DY.Bytes.Def where whole := BytesPart.Functor

  public instance : DY.Bytes.Has BytesPart.Functor :=
    inferInstanceAs (DY.Bytes.Has DY.Bytes.Functor)
-/
#guard_msgs (whitespace := lax) in
combine% toplevel? Bytes from Literal, Hash

example: Bytes has% Literal := inferInstance
example: Bytes has% Hash := inferInstance

end SuggestToplevel

namespace SuggestClass

-- `class?` does the same for `class`
/--
info: Try this:
  [apply] class HasSuggested where
    [hasSuggested0 : DY.Bytes.Def]
    [hasSuggested1 : DY.Bytes has% Literal]
    [hasSuggested2 : Hypothesis 0]

  attribute [reducible, scoped instance] HasSuggested.hasSuggested0

  attribute [reducible, scoped instance] HasSuggested.hasSuggested1

  attribute [scoped instance] HasSuggested.hasSuggested2
-/
#guard_msgs (whitespace := lax) in
combine% class? HasSuggested where
  Bytes from Literal
  [Hypothesis 0]

example [HasSuggested]: Bytes has% Literal := inferInstance

-- the docstring and the visibility are given to the class
/--
info: Try this:
  [apply] /-- A documented class. -/
  public class HasDocumented where
    [hasDocumented0 : Hypothesis 0]

  attribute [scoped instance] HasDocumented.hasDocumented0
-/
#guard_msgs (whitespace := lax) in
/-- A documented class. -/
public combine% class? HasDocumented where
  [Hypothesis 0]

/-- Without `?`. -/
public combine% class HasDocumented' extends HasDocumented where
  [Hypothesis 1]

end SuggestClass

/-! ## Options -/

namespace Merge

combine% part Bytes from Hash

public def rule.attackerKnows [Bytes.Def] [Bytes has% Merge] [Hypothesis 0]: Bytes.AttackerKnows.Part BytesPart.Functor where
  Pred _ _ := False

-- `+merge` assumes that `Bytes` has the part being defined, after the other parameters
combine% part [Hypothesis 0] : Bytes.AttackerKnows +merge from rule

/--
info: @attackerKnows : [inst : Bytes.Def] →
  [Hypothesis 0] → [Bytes.Has BytesPart.Functor] → Bytes.AttackerKnows.Part BytesPart.Functor
-/
#guard_msgs in
#check @attackerKnows

end Merge

namespace MergeNoAutoHas

combine% part Bytes from Hash

public def rule.attackerKnows [Bytes.Def] [Bytes has% MergeNoAutoHas] [Hypothesis 0]: Bytes.AttackerKnows.Part BytesPart.Functor where
  Pred _ _ := False

-- with `+noAutoHas`, the parameter is written by hand, where the user wants it
combine% part [Bytes has% MergeNoAutoHas] [Hypothesis 0] : Bytes.AttackerKnows +merge +noAutoHas from rule

/--
info: @attackerKnows : [inst : Bytes.Def] →
  [Bytes.Has BytesPart.Functor] → [Hypothesis 0] → Bytes.AttackerKnows.Part BytesPart.Functor
-/
#guard_msgs in
#check @attackerKnows

end MergeNoAutoHas

/-! ## Errors -/

namespace Errors

/-- error: Unknown constant `Unknown` -/
#guard_msgs in
combine% part Bytes from ...Unknown

/-- error: `Nat` is not a list of parts: it must be declared using `combine% def` -/
#guard_msgs in
combine% part Bytes from ...Nat

/-- error: unknown component `Foo`: it must be declared using `combine% component` -/
#guard_msgs in
combine% part Foo from Literal

/-- error: unknown component `Foo`: it must be declared using `combine% component` -/
#guard_msgs in
combine% toplevel Foo from Literal

/-- error: the component `DY.TransitionSystem` has no top-level form: it can only be used with `combine% part` -/
#guard_msgs in
combine% toplevel TransitionSystem from Network

/--
error: the component `Trace.invariant_of_reachable` cannot be used in `combine% class`: no rule of `combine_fields` handles it
-/
#guard_msgs in
combine% class NoToplevelForm where
  Trace.invariant_of_reachable from Network

/-- error: unknown option `+merge` for the component `Bytes.length`: it must be declared using `combine% option` -/
#guard_msgs in
combine% part Bytes.length +merge from Literal

/-- error: unknown option `+foo` for the component `Bytes.AttackerKnows`: it must be declared using `combine% option` -/
#guard_msgs in
combine% part Bytes.AttackerKnows +foo from Literal

/-- error: unknown option `+foo` for the component `Bytes.AttackerKnows`: it must be declared using `combine% option` -/
#guard_msgs in
combine% part Bytes.AttackerKnows +merge +foo from Literal

/-- error: the option `+noAutoHas` can only be used with `+merge` -/
#guard_msgs in
combine% part Bytes.AttackerKnows +noAutoHas from Literal

/-- error: the options `+noAutoHas` and `+noAutoExecHas` cannot be used together -/
#guard_msgs in
combine% part Trace.publishable_of_baseAttackerKnows +noAutoHas +noAutoExecHas from Network

-- a part that lacks the member of a component: the error is reported once
/-- error: Unknown identifier `Literal.TracePart.Exec` -/
#guard_msgs in
combine% part ExecTrace from Literal


end Errors

/-! ## `combine% toplevel` -/

namespace Toplevel

combine% toplevel Bytes, Bytes.length from ...BytesParts

example: (inferInstance: Bytes.Def).whole = BytesPart.Functor := rfl
example: Bytes has% Hash := inferInstance
example: Bytes.length has% Concat := inferInstance

-- top-level provides what a bundle with the same phrase assumes (the plain fields aside)
local instance (n: Nat): Hypothesis n where
instance: HasTestBytes where

end Toplevel

end DY.Tests.CombineMacro
