module

public import DY.Bytes
public import DY.Trace
public import DY.Misc.Instances

namespace DY.Literal

public
class CanLiteral (Bytes: Type u) where
  literalToBytes: ByteArray → Bytes
  bytesToLiteral: Bytes → Option ByteArray

export CanLiteral (literalToBytes)
export CanLiteral (bytesToLiteral)

-- Constructors

section Constructors

namespace Literal

public
structure BytesPart.Functor (Bytes: Type) where
  lit: ByteArray

public
instance: ALaCarte.FunctorSizeOf BytesPart.Functor where
  sizeOf | {lit := _} => 0

public
instance: ALaCarte.Representable BytesPart.Functor where
  CtorId := Unit
  ctors | () => { Data := ByteArray, nRec := 0 }

  toRepr | {lit} => {
    id := ()
    data := lit
    as := #v[]
  }
  fromRepr
  | {id, data := lit, as} =>
    { lit }
  fromRepr_toRepr | {lit} => by rfl
  toRepr_fromRepr
  | {id, data, as} => by
    simp_all <;> grind
  sizeOf_eq | {lit := _} => by simp +arith [ALaCarte.FunctorSizeOf.sizeOf]

public instance: ALaCarte.RepresentableDecidableEq BytesPart.Functor where
public instance: ALaCarte.RepresentableOrd BytesPart.Functor where

public instance: Bytes.Part BytesPart.Functor where

public
def BytesPart.length [Bytes.Def]: Bytes.length.Part BytesPart.Functor :=
  fun { lit := lit } _ =>
    lit.size


end Literal

#combine into Bytes, Bytes.length from
  Literal,

public
abbrev Literal.BytesPart.Functor.pack [Bytes.Def] [Bytes.Has BytesPart.Functor] (x: Literal.BytesPart.Functor Bytes) := BytesView.pack x

public
instance [Bytes.Def] [Bytes.Has BytesPart.Functor]: CanLiteral Bytes where
  literalToBytes lit :=
    ({ lit }: Literal.BytesPart.Functor Bytes).pack

  bytesToLiteral buf :=
    match buf.view? Literal.BytesPart.Functor with
    | some { lit } =>
      some lit
    | none => none

public
theorem bytesToLiteral_literalToBytes
  [Bytes.Def] [Bytes.Has BytesPart.Functor]
  (lit: ByteArray)
  : bytesToLiteral (literalToBytes lit: Bytes) = some lit
:= by
  simp only [bytesToLiteral, literalToBytes]
  grind

public
theorem literalToBytes_bytesToLiteral
  [Bytes.Def] [Bytes.Has BytesPart.Functor]
  (buf: Bytes)
  : match bytesToLiteral buf with
    | none => True
    | some lit =>
      buf = literalToBytes lit
:= by
  simp only [bytesToLiteral, literalToBytes]
  grind

@[simp]
public
theorem length_literalToBytes
  [Bytes.Def] [Bytes.length.Def]
  [Bytes.Has BytesPart.Functor] [Bytes.length.Has BytesPart.length]
  (buf: ByteArray)
  : Bytes.length (literalToBytes buf) = buf.size
:= by
  simp only [literalToBytes]
  grind [Literal.BytesPart.length]

end Constructors

section AttackerKnowledge

public
def literalToBytes.attackerKnows [Bytes.Def] [Bytes.Has BytesPart.Functor]: Bytes.AttackerKnows.Part BytesPart.Functor where
  Pred p out :=
    ∃ lit,
      out = literalToBytes lit

#combine [Bytes.Has BytesPart.Functor] into Bytes.AttackerKnows.merge from
  literalToBytes,

variable [Bytes.Def] [Bytes.Has BytesPart.Functor]
variable [ExecTrace.Def] [Trace.BaseAttackerKnows.Def]
variable [Bytes.AttackerKnows.Def] [Bytes.AttackerKnows.Has attackerKnows]

public
theorem attackerKnows_literalToBytes
  (lit: ByteArray) (tr: ExecTrace)
  : (literalToBytes lit: Bytes).AttackerKnows tr
:= by
  apply Bytes.AttackerKnows.of_operation literalToBytes.attackerKnows
  simp only [literalToBytes.attackerKnows]
  exists lit

end AttackerKnowledge

section Invariants

section Definition

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def]

public
def Literal.BytesPart.invariants: Bytes.Invariants.Part Literal.BytesPart.Functor where
  WellFormed := fun {lit := _} _rec _tr =>
    True

  usage := fun {lit := _} _rec _tr => Usage.nothing

  label := fun {lit := _} _rec _tr =>
    Label.pub

  Invariant := fun {lit := _} _rec _tr =>
    True

public
theorem Literal.BytesPart.invariantsLawful [Bytes.Invariants.Def]: Bytes.Invariants.Part.Lawful Literal.BytesPart.invariants where

end Definition

#combine into
  Bytes.Invariants,
  Bytes.Invariants.Lawful
from
  Literal,

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def] [Bytes.Has BytesPart.Functor]

@[simp]
public
theorem literalToBytes.wellFormed
  [Bytes.WellFormed.Def] [Bytes.WellFormed.Has Literal.BytesPart.invariants.WellFormed]
  (lit: ByteArray) (tr: ProofTrace)
  : (literalToBytes lit: Bytes).WellFormed tr
:= by
  simp [literalToBytes, Bytes.wellFormed_pack, Literal.BytesPart.invariants]

@[simp]
public
theorem literalToBytes.label
  [Bytes.Invariants.Def] [Bytes.Invariants.Has BytesPart.invariants]
  (lit: ByteArray) (tr: ProofTrace)
  : (literalToBytes lit: Bytes).label tr = Label.pub
:= by
  simp [literalToBytes, Bytes.label_pack, Literal.BytesPart.invariants]

@[simp]
public
theorem literalToBytes.invariant
  [Bytes.Invariants.Def] [Bytes.Invariants.Has BytesPart.invariants]
  (lit: ByteArray) (tr: ProofTrace)
  : (literalToBytes lit: Bytes).Invariant tr
:= by
  simp [literalToBytes, Bytes.invariant_pack, Literal.BytesPart.invariants]

end Invariants

section AttackerKnowledgeTheorem

variable [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
variable [Bytes.Def] [Bytes.Invariants.Def]
variable [Bytes.Has BytesPart.Functor]
variable [Bytes.Invariants.Has BytesPart.invariants]

public
instance: Bytes.publishable_of_attackerKnows.Part literalToBytes.attackerKnows where
  pf := by
    simp only [literalToBytes.attackerKnows]
    intro out tr h_tr ⟨lit, h_out⟩
    subst h_out
    simp [Bytes.Publishable]
    grind

end AttackerKnowledgeTheorem
section AttackerKnowledgeTheorem

#combine [Bytes.Has BytesPart.Functor] [Bytes.Invariants.Has BytesPart.invariants] into Bytes.publishable_of_attackerKnows.merge from
  literalToBytes,

end AttackerKnowledgeTheorem

end DY.Literal
