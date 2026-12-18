module

public import DY.Bytes
public import DY.Trace
public import DY.Misc.Instances

namespace DY.KdfExtract

public
class CanKdfExtract (Bytes: Type u) where
  kdfExtract: (salt: Bytes) → (ikm: Bytes) → Bytes

export CanKdfExtract (kdfExtract)

section Constructors

namespace KdfExtract

public
structure BytesPart.Functor (Bytes: Type) where
  salt: Bytes
  ikm: Bytes

public
instance: ALaCarte.FunctorSizeOf BytesPart.Functor where
  sizeOf | {salt, ikm} => sizeOf salt + sizeOf ikm

public
instance: ALaCarte.Representable BytesPart.Functor where
  CtorId := Unit
  ctors | () => { Data := Unit, nRec := 2 }

  toRepr | {salt, ikm} => {
    id := ()
    data := ()
    as := #v[salt, ikm]
  }
  fromRepr
  | {id, data, as} =>
    let salt := as[0]
    let ikm := as[1]
    { salt, ikm }
  fromRepr_toRepr | {salt, ikm} => by rfl
  toRepr_fromRepr
  | {id, data, as} => by
    simp_all <;> grind
  sizeOf_eq | {salt, ikm} => by simp +arith [ALaCarte.FunctorSizeOf.sizeOf]

public instance: ALaCarte.RepresentableDecidableEq BytesPart.Functor where
public instance: ALaCarte.RepresentableOrd BytesPart.Functor where
public instance: Bytes.Part BytesPart.Functor where

public
def BytesPart.length [Bytes.Def]: Bytes.length.Part BytesPart.Functor :=
  fun _ _ =>
    32

end KdfExtract

combine% part Bytes, Bytes.length from
  KdfExtract,

public
abbrev KdfExtract.BytesPart.Functor.pack [Bytes.Def] [Bytes has% KdfExtract] (x: KdfExtract.BytesPart.Functor Bytes) := BytesView.pack x

variable [Bytes.Def] [Bytes has% DY.KdfExtract]

public
instance: CanKdfExtract Bytes where
  kdfExtract salt ikm := ({salt, ikm}: KdfExtract.BytesPart.Functor Bytes).pack

end Constructors

section AttackerKnowledge

public
def kdfExtract.attackerKnows [Bytes.Def] [Bytes has% DY.KdfExtract]: Bytes.AttackerKnows.Part BytesPart.Functor where
  Pred p out :=
    ∃ salt ikm,
      out = kdfExtract salt ikm ∧
      p salt ∧
      p ikm

combine% part [Bytes has% DY.KdfExtract] : Bytes.AttackerKnows +merge from
  kdfExtract,

variable [Bytes.Def] [Bytes has% DY.KdfExtract]
variable [ExecTrace.Def] [Trace.BaseAttackerKnows.Def]
variable [Bytes.AttackerKnows.Def] [Bytes.AttackerKnows has% DY.KdfExtract]

public
theorem attackerKnows_kdfExtract
  (salt ikm: Bytes) (tr: ExecTrace)
  : salt.AttackerKnows tr →
    ikm.AttackerKnows tr →
    (kdfExtract salt ikm).AttackerKnows tr
:= by
  intro h_salt h_ikm
  apply Bytes.AttackerKnows.of_operation kdfExtract.attackerKnows
  simp only [kdfExtract.attackerKnows]
  grind

end AttackerKnowledge

section Invariants

section Definition

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def]

public
def KdfExtract.BytesPart.invariants: Bytes.Invariants.Part KdfExtract.BytesPart.Functor where
  WellFormed := fun {salt, ikm} rec tr =>
    (rec salt) tr ∧ (rec ikm) tr

  usage := fun {salt, ikm} rec tr => Usage.nothing

  label := fun {salt, ikm} rec tr =>
    Label.meet ((rec salt) tr) ((rec ikm) tr)

  Invariant := fun {salt, ikm} rec tr =>
    (rec salt) tr ∧ (rec ikm) tr

public
theorem KdfExtract.BytesPart.invariantsLawful [Bytes.Invariants.Def]: Bytes.Invariants.Part.Lawful KdfExtract.BytesPart.invariants where

end Definition

combine% part
  Bytes.Invariants,
  Bytes.Invariants.Lawful
from
  KdfExtract,

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def] [Bytes has% DY.KdfExtract]

@[simp]
public
theorem kdfExtract.wellFormed
  [Bytes.WellFormed.Def] [Bytes.WellFormed has% KdfExtract]
  (salt ikm: Bytes) (tr: ProofTrace)
  : (kdfExtract salt ikm).WellFormed tr = (salt.WellFormed tr ∧ ikm.WellFormed tr)
:= by
  simp [kdfExtract, Bytes.wellFormed_pack, KdfExtract.BytesPart.invariants]

@[simp]
public
theorem kdfExtract.label
  [Bytes.Invariants.Def] [Bytes.Invariants has% DY.KdfExtract]
  (salt ikm: Bytes) (tr: ProofTrace)
  : (kdfExtract salt ikm).label tr = Label.meet (salt.label tr) (ikm.label tr)
:= by
  simp [kdfExtract, Bytes.label_pack, KdfExtract.BytesPart.invariants]

@[simp]
public
theorem kdfExtract.invariant
  [Bytes.Invariants.Def] [Bytes.Invariants has% DY.KdfExtract]
  (salt ikm: Bytes) (tr: ProofTrace)
  : (kdfExtract salt ikm).Invariant tr = (salt.Invariant tr ∧ ikm.Invariant tr)
:= by
  simp [kdfExtract, Bytes.invariant_pack, KdfExtract.BytesPart.invariants]

end Invariants

section HoareTriples

variable [Bytes.Def] [Bytes has% DY.KdfExtract]
variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Invariants.Def] [Bytes.Invariants has% DY.KdfExtract]

public
instance
  (salt ikm: Bytes)
  : HoareTriplePure
    (kdfExtract salt ikm)
    (fun tr =>
      salt.Invariant tr ∧
      ikm.Invariant tr
    )
    (fun res tr =>
      res.Invariant tr ∧
      res.label tr = (salt.label tr).meet (ikm.label tr)
      -- and usage
    )
where
  pf := by
    grind [kdfExtract.invariant, kdfExtract.label]

end HoareTriples

section AttackerKnowledgeTheorem

variable [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
variable [Bytes.Def] [Bytes.Invariants.Def]
variable [Bytes has% DY.KdfExtract]
variable [Bytes.Invariants has% DY.KdfExtract]

public
instance: Bytes.publishable_of_attackerKnows.Part kdfExtract.attackerKnows where
  pf := by
    simp only [kdfExtract.attackerKnows]
    intro out tr h_tr ⟨salt, ikm, ⟨ h_out, h_inputs ⟩⟩
    subst h_out
    simp [Bytes.Publishable]
    grind

end AttackerKnowledgeTheorem
section AttackerKnowledgeTheorem

combine% part [Bytes has% DY.KdfExtract] [Bytes.Invariants has% DY.KdfExtract] : Bytes.publishable_of_attackerKnows +merge from
  kdfExtract,

end AttackerKnowledgeTheorem

end DY.KdfExtract
