module

public import DY.Bytes
public import DY.Trace
public import DY.Misc.Instances

namespace DY.KdfExpand

public
class CanKdfExpand (Bytes: Type u) where
  kdfExpand: (prk: Bytes) → (info: Bytes) → (len: Nat) → Bytes

export CanKdfExpand (kdfExpand)

section Constructors

namespace KdfExpand

public
structure BytesPart.Functor (Bytes: Type) where
  prk: Bytes
  info: Bytes
  len: Nat

public
instance: ALaCarte.FunctorSizeOf BytesPart.Functor where
  sizeOf | {prk, info, ..} => sizeOf prk + sizeOf info

public
instance: ALaCarte.Representable BytesPart.Functor where
  CtorId := Unit
  ctors | () => { Data := Nat, nRec := 2 }

  toRepr | {prk, info, len} => {
    id := ()
    data := len
    as := #v[prk, info]
  }
  fromRepr
  | {id, data, as} =>
    let prk := as[0]
    let info := as[1]
    let len := data
    { prk, info, len }
  fromRepr_toRepr | {prk, info, len} => by rfl
  toRepr_fromRepr
  | {id, data, as} => by
    simp_all <;> grind
  sizeOf_eq | {prk, info, len} => by simp +arith [ALaCarte.FunctorSizeOf.sizeOf]

public instance: ALaCarte.RepresentableDecidableEq BytesPart.Functor where
public instance: ALaCarte.RepresentableOrd BytesPart.Functor where
public instance: Bytes.Part BytesPart.Functor where

public
def BytesPart.length [Bytes.Def]: Bytes.length.Part BytesPart.Functor :=
  fun { len, .. } _ =>
    len

end KdfExpand

#combine into Bytes, Bytes.length from
  KdfExpand,

variable [Bytes.Def] [Bytes.Has BytesPart.Functor]

public
abbrev KdfExpand.BytesPart.Functor.pack (x: KdfExpand.BytesPart.Functor Bytes) := BytesView.pack x

public
instance: CanKdfExpand Bytes where
  kdfExpand prk info len := ({prk, info, len}: KdfExpand.BytesPart.Functor Bytes).pack

end Constructors

section AttackerKnowledge

public
def kdfExpand.attackerKnows [Bytes.Def] [Bytes.Has BytesPart.Functor]: Bytes.AttackerKnows.Part BytesPart.Functor where
  Pred p out :=
    ∃ prk info len,
      out = kdfExpand prk info len ∧
      p prk ∧
      p info

#combine [Bytes.Has BytesPart.Functor] into Bytes.AttackerKnows.merge from
  kdfExpand,

variable [Bytes.Def] [Bytes.Has BytesPart.Functor]
variable [ExecTrace.Def] [Trace.BaseAttackerKnows.Def]
variable [Bytes.AttackerKnows.Def] [Bytes.AttackerKnows.Has attackerKnows]

public
theorem attackerKnows_kdfExpand
  (prk info: Bytes) (len: Nat) (tr: ExecTrace)
  : prk.AttackerKnows tr →
    info.AttackerKnows tr →
    (kdfExpand prk info len).AttackerKnows tr
:= by
  intro h_prk h_info
  apply Bytes.AttackerKnows.of_operation kdfExpand.attackerKnows
  simp only [kdfExpand.attackerKnows]
  grind

end AttackerKnowledge

section Invariants

section Definition
public
class KdfExpandInvariant [ExecTrace.Def] [Bytes.Def] where
  usage (prkUsage: Usage) (info: Bytes): Usage
  label (prkUsage: Usage) (prkLabel: Label) (info: Bytes): Label
  label_sound (prkUsage: Usage) (prkLabel: Label) (info: Bytes)
    : ∀ tr, (label prkUsage prkLabel info).CanFlow prkLabel tr
    := by grind

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def]

public
def KdfExpand.BytesPart.invariants [KdfExpandInvariant] : Bytes.Invariants.Part KdfExpand.BytesPart.Functor where
  WellFormed := fun {prk, info, len} rec tr =>
    (rec prk) tr ∧ (rec info) tr

  usage := fun {prk, info, len} rec tr =>
    KdfExpandInvariant.usage ((rec prk) tr) info

  label := fun {prk, info, len} rec tr =>
    KdfExpandInvariant.label (prk.usage tr) ((rec prk) tr) info

  Invariant := fun {prk, info, len} rec tr =>
    (rec prk) tr ∧ (rec info) tr

public
theorem KdfExpand.BytesPart.invariantsLawful [Bytes.Invariants.Def] [KdfExpandInvariant]: Bytes.Invariants.Part.Lawful KdfExpand.BytesPart.invariants where

end Definition

#combine [KdfExpandInvariant] into
  Bytes.Invariants,
  Bytes.Invariants.Lawful
from
  KdfExpand,

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def] [Bytes.Has BytesPart.Functor]

@[simp]
public
theorem kdfExpand.wellFormed
  [KdfExpandInvariant]
  [Bytes.WellFormed.Def] [Bytes.WellFormed.Has KdfExpand.BytesPart.invariants.WellFormed]
  (prk info: Bytes) (len: Nat) (tr: ProofTrace)
  : (kdfExpand prk info len).WellFormed tr = (prk.WellFormed tr ∧ info.WellFormed tr)
:= by
  simp [kdfExpand, Bytes.wellFormed_pack, KdfExpand.BytesPart.invariants]

@[simp]
public
theorem kdfExpand.hasUsage
  [KdfExpandInvariant]
  [Bytes.Invariants.Def] [Bytes.Invariants.Has BytesPart.invariants]
  (prk info: Bytes) (len: Nat) (prkUsage: Usage) (tr: ProofTrace)
  : prk.HasUsage prkUsage tr →
    (kdfExpand prk info len).HasUsage (KdfExpandInvariant.usage prkUsage info) tr
:= by
  have := KdfExpandInvariant.label_sound (prk.usage tr) (prk.label tr) info tr.erase
  simp [kdfExpand, Bytes.HasUsage, Bytes.usage_pack, KdfExpand.BytesPart.invariants]
  grind [Label.canFlow_trans]

@[simp]
public
theorem kdfExpand.label
  [KdfExpandInvariant]
  [Bytes.Invariants.Def] [Bytes.Invariants.Has BytesPart.invariants]
  (prk info: Bytes) (len: Nat) (prkUsage: Usage) (tr: ProofTrace)
  : prk.HasUsage prkUsage tr →
    ((kdfExpand prk info len).label tr).Equivalent (KdfExpandInvariant.label prkUsage (prk.label tr) info) tr.erase
:= by
  have := KdfExpandInvariant.label_sound (prk.usage tr) (prk.label tr) info tr.erase
  have := KdfExpandInvariant.label_sound prkUsage (prk.label tr) info tr.erase
  simp [kdfExpand, Bytes.label_pack, KdfExpand.BytesPart.invariants, Bytes.HasUsage]
  grind [Label.canFlow_trans]

@[simp]
public
theorem kdfExpand.invariant
  [KdfExpandInvariant]
  [Bytes.Invariants.Def] [Bytes.Invariants.Has BytesPart.invariants]
  (prk info: Bytes) (len: Nat) (tr: ProofTrace)
  : (kdfExpand prk info len).Invariant tr = (prk.Invariant tr ∧ info.Invariant tr)
:= by
  simp [kdfExpand, Bytes.invariant_pack, KdfExpand.BytesPart.invariants]

end Invariants

section HoareTriples

variable [Bytes.Def] [Bytes.Has BytesPart.Functor]
variable [ExecTrace.Def] [ProofTrace.Def]
variable [KdfExpandInvariant]
variable [Bytes.Invariants.Def] [Bytes.Invariants.Has BytesPart.invariants]

public
instance
  (prk info: Bytes) (len: Nat)
  : HasGhostArgumentType (kdfExpand prk info len) Usage
where
  dummy := ()

public
instance
  (prk info: Bytes) (len: Nat) (prkUsage: Usage)
  : HoareTriplePureGhost
    (kdfExpand prk info len)
    (prkUsage)
    (fun tr =>
      prk.Invariant tr ∧
      prk.HasUsage prkUsage tr ∧
      info.Publishable tr
    )
    (fun res tr =>
      res.Invariant tr ∧
      (res.label tr).Equivalent (KdfExpandInvariant.label prkUsage (prk.label tr) info) tr.erase ∧
      res.HasUsage (KdfExpandInvariant.usage prkUsage info) tr
    )
where
  pf := by
    grind [kdfExpand.invariant, kdfExpand.label, kdfExpand.hasUsage]

end HoareTriples

section AttackerKnowledgeTheorem

variable [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
variable [Bytes.Def] [Bytes.Invariants.Def]
variable [Bytes.Has BytesPart.Functor]
variable [KdfExpandInvariant]
variable [Bytes.Invariants.Has BytesPart.invariants]

public
instance: Bytes.publishable_of_attackerKnows.Part kdfExpand.attackerKnows where
  pf := by
    simp only [kdfExpand.attackerKnows]
    intro out tr h_tr ⟨prk, info, len, ⟨ h_out, h_inputs ⟩⟩
    subst h_out
    simp [Bytes.Publishable]
    have: prk.HasUsage (prk.usage tr) tr := by simp [Bytes.HasUsage]
    have := KdfExpandInvariant.label_sound (prk.usage tr) (prk.label tr) info tr.erase
    have := kdfExpand.label prk info len (prk.usage tr) tr
    grind [Label.canFlow_trans]

end AttackerKnowledgeTheorem
section AttackerKnowledgeTheorem

#combine [KdfExpandInvariant] [Bytes.Has BytesPart.Functor] [Bytes.Invariants.Has BytesPart.invariants] into Bytes.publishable_of_attackerKnows.merge from
  kdfExpand,

end AttackerKnowledgeTheorem

end DY.KdfExpand
