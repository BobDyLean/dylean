module

public import DY.Bytes
public import DY.Trace
public import DY.Misc.Instances
public import DY.Trace.Manipulation -- HoareTriplePure
public import DY.Actions.ProtocolEvent
public import DY.Actions.Network
public import DY.Meta

namespace DY.Signature'

public
class CanSign (Bytes: Type u) where
  vk: (sk: Bytes) → Bytes
  sign: (sk: Bytes) → (nonce: Bytes) → (msg: Bytes) → Bytes
  verify: (vk: Bytes) → (msg: Bytes) → (sig: Bytes) → Bool

export CanSign (vk)
export CanSign (sign)
export CanSign (verify)

section Constructors

namespace Vk

public
structure BytesPart.Functor (Bytes: Type) where
  sk: Bytes

public
instance: ALaCarte.FunctorSizeOf BytesPart.Functor where
  sizeOf | {sk} => sizeOf sk

public
instance: ALaCarte.Representable BytesPart.Functor where
  CtorId := Unit
  ctors | () => { Data := Unit, nRec := 1 }

  toRepr | {sk} => {
    id := ()
    data := ()
    as := #v[sk]
  }
  fromRepr
  | {id, data, as} =>
    let sk := as[0]
    { sk }
  fromRepr_toRepr | {sk} => by rfl
  toRepr_fromRepr
  | {id, data, as} => by
    simp_all <;> grind
  sizeOf_eq | {sk} => by simp +arith [ALaCarte.FunctorSizeOf.sizeOf]

public instance: ALaCarte.RepresentableDecidableEq BytesPart.Functor where
public instance: ALaCarte.RepresentableOrd BytesPart.Functor where
public instance: Bytes.Part BytesPart.Functor where

public
def BytesPart.length [Bytes.Def]: Bytes.length.Part BytesPart.Functor :=
  fun _ _ =>
    32

end Vk

namespace Sign

public
structure BytesPart.Functor (Bytes: Type) where
  sk: Bytes
  nonce: Bytes
  msg: Bytes

public
instance: ALaCarte.FunctorSizeOf BytesPart.Functor where
  sizeOf | {sk, nonce, msg} => sizeOf sk + sizeOf nonce + sizeOf msg

public
instance: ALaCarte.Representable BytesPart.Functor where
  CtorId := Unit
  ctors | () => { Data := Unit, nRec := 3 }

  toRepr | {sk, nonce, msg} => {
    id := ()
    data := ()
    as := #v[sk, nonce, msg]
  }
  fromRepr
  | {id, data, as} =>
    let sk := as[0]
    let nonce := as[1]
    let msg := as[2]
    { sk, nonce, msg }
  fromRepr_toRepr | {sk, nonce, msg} => by rfl
  toRepr_fromRepr
  | {id, data, as} => by
    simp_all <;> grind
  sizeOf_eq | {sk, nonce, msg} => by simp +arith [ALaCarte.FunctorSizeOf.sizeOf]

public instance: ALaCarte.RepresentableDecidableEq BytesPart.Functor where
public instance: ALaCarte.RepresentableOrd BytesPart.Functor where
public instance: Bytes.Part BytesPart.Functor where

public
def BytesPart.length [Bytes.Def]: Bytes.length.Part BytesPart.Functor :=
  fun _ _ =>
    64

end Sign

#combine into Bytes, Bytes.length from
  Vk,
  Sign

variable [Bytes.Def] [Bytes.Has BytesPart.Functor]

public abbrev Vk.BytesPart.Functor.pack (x: Vk.BytesPart.Functor Bytes) := BytesView.pack x
public abbrev Sign.BytesPart.Functor.pack (x: Sign.BytesPart.Functor Bytes) := BytesView.pack x

public
instance: CanSign Bytes where
  vk sk :=
    ({sk}: Vk.BytesPart.Functor Bytes).pack

  sign sk nonce msg :=
    ({sk, nonce, msg}: Sign.BytesPart.Functor Bytes).pack

  verify vk msg sig :=
    match sig.view? Sign.BytesPart.Functor with
    | some { sk, nonce := _, msg := msg' } =>
      msg = msg' &&
      vk = ({sk} : Vk.BytesPart.Functor Bytes).pack
    | none => false

public
theorem verify_sign
  (sk nonce msg: Bytes)
  : verify (vk sk) msg (sign sk nonce msg) = true
:= by
  simp only [verify, vk, sign]
  grind

end Constructors

section AttackerKnowledge

public
def vk.attackerKnows [Bytes.Def] [Bytes.Has BytesPart.Functor]: Bytes.AttackerKnows.Part BytesPart.Functor where
  Pred p out :=
    ∃ sk,
      out = vk sk ∧
      p sk

public
def sign.attackerKnows [Bytes.Def] [Bytes.Has BytesPart.Functor]: Bytes.AttackerKnows.Part BytesPart.Functor where
  Pred p out :=
    ∃ sk nonce msg,
      out = sign sk nonce msg ∧
      p sk ∧
      p nonce ∧
      p msg

#combine [Bytes.Has BytesPart.Functor] into Bytes.AttackerKnows.merge from
  vk,
  sign

variable [Bytes.Def] [Bytes.Has BytesPart.Functor]
variable [ExecTrace.Def] [Trace.BaseAttackerKnows.Def]
variable [Bytes.AttackerKnows.Def] [Bytes.AttackerKnows.Has attackerKnows]

public
theorem attackerKnows_vk
  (sk: Bytes) (tr: ExecTrace)
  : sk.AttackerKnows tr →
    (vk sk).AttackerKnows tr
:= by
  intro h_inp
  apply Bytes.AttackerKnows.of_operation vk.attackerKnows
  simp only [vk.attackerKnows]
  grind

public
theorem attackerKnows_sign
  (sk nonce msg: Bytes) (tr: ExecTrace)
  : sk.AttackerKnows tr →
    nonce.AttackerKnows tr →
    msg.AttackerKnows tr →
    (sign sk nonce msg).AttackerKnows tr
:= by
  intro h_inp h_nonce h_msg
  apply Bytes.AttackerKnows.of_operation sign.attackerKnows
  simp only [sign.attackerKnows]
  grind

end AttackerKnowledge

namespace Broken

variable [Bytes.Def]

-- not exposed to the attacker through attacker knowledge,
-- but through a Traceful function
public
def vkInvert [Bytes.Has BytesPart.Functor] (pk: Bytes): Err Bytes :=
  match pk.view? Vk.BytesPart.Functor with
  | some { sk } => some sk
  | none => none

public
theorem vkInvert_vk
  [Bytes.Has BytesPart.Functor]
  (sk: Bytes)
  : vkInvert (vk sk) = some sk
:= by
  simp only [vk, vkInvert]
  grind

public
theorem vk_vkInvert
  [Bytes.Has BytesPart.Functor]
  (pk: Bytes)
  : match vkInvert pk with
    | none => True
    | some sk => vk sk = pk
:= by
  simp only [vk, vkInvert]
  grind

public
structure BrokenVkEvent where
  brokenVk: Bytes

#combine into ExecTrace, Trace.BaseAttackerKnows from ProtocolEvent BrokenVkEvent

variable [ExecTrace.Def] [ExecTrace.Has TracePart.Exec]

public
def ThisVkHasBeenBroken (brokenVk: Bytes) (tr: ExecTrace): Prop :=
  tr.EventLogged ({brokenVk}: BrokenVkEvent)

theorem ThisVkHasBeenBroken.mono
  (brokenVk: Bytes) (tr1 tr2: ExecTrace)
  : tr1 ≤ tr2 →
    ThisVkHasBeenBroken brokenVk tr1 →
    ThisVkHasBeenBroken brokenVk tr2
:= by
  simp only [ThisVkHasBeenBroken]
  grind

grind_pattern ThisVkHasBeenBroken.mono => tr1 ≤ tr2, ThisVkHasBeenBroken brokenVk tr1

public
def OneVkHasBeenBroken (tr: ExecTrace): Prop :=
  ∃ brokenVk, ThisVkHasBeenBroken brokenVk tr

theorem OneVkHasBeenBroken.mono
  (tr1 tr2: ExecTrace)
  : tr1 ≤ tr2 →
    OneVkHasBeenBroken tr1 →
    OneVkHasBeenBroken tr2
:= by
  simp only [OneVkHasBeenBroken]
  grind

grind_pattern OneVkHasBeenBroken.mono => tr1 ≤ tr2, OneVkHasBeenBroken tr1

@[expose]
public
def label (brokenVk: Bytes): Label where
  IsCorrupt tr := ThisVkHasBeenBroken brokenVk tr

variable [Bytes.Has Signature'.BytesPart.Functor]
variable [ExecTrace.Has Network.TracePart.Exec]

public
def breakVk (msgHandle: Nat): Traceful Nat := do
  let pk ← Network.receiveMessage msgHandle
  ProtocolEvent.logEvent ({brokenVk := pk}: BrokenVkEvent)
  let sk ← vkInvert pk
  let handle ← Network.sendMessage sk
  return handle

@[expose]
public
def breakVk.transitionSystem: TransitionSystem := .make (fun handle => breakVk handle)

end Broken

section Invariants

section Definition

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def] [Bytes.Has Signature'.BytesPart.Functor]
variable [ExecTrace.Has Broken.TracePart.Exec]

public
def Vk.BytesPart.invariants: Bytes.Invariants.Part Vk.BytesPart.Functor where
  WellFormed := fun {sk := sk} rec tr =>
    (rec sk) tr

  usage := fun {sk := sk} rec tr =>
    Usage.nothing

  label := fun {sk := sk} rec tr =>
    Label.pub

  Invariant := fun {sk := sk} rec tr =>
    (sk.label tr).CanFlow (Broken.label (vk sk)) tr.erase ∧
    (rec sk) tr

public
theorem Vk.BytesPart.invariantsLawful [Bytes.Invariants.Def]: Bytes.Invariants.Part.Lawful Vk.BytesPart.invariants where

end Definition

section VkLemmas

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def] [Bytes.Has Signature'.BytesPart.Functor]
variable [ExecTrace.Has Broken.TracePart.Exec]
variable [Bytes.Invariants.Def] [Bytes.Invariants.Has Vk.BytesPart.invariants]

@[simp]
public
theorem vk.wellFormed
  (inp: Bytes) (tr: ProofTrace)
  : (vk inp).WellFormed tr = inp.WellFormed tr
:= by
  simp [vk, Bytes.wellFormed_pack, Vk.BytesPart.invariants]

@[simp]
public
theorem vk.label
  (inp: Bytes) (tr: ProofTrace)
  : (vk inp).label tr = Label.pub
:= by
  simp [vk, Bytes.label_pack, Vk.BytesPart.invariants]

@[simp]
public
theorem vk.invariant
  (sk: Bytes) (tr: ProofTrace)
  : sk.Invariant tr →
    (sk.label tr).CanFlow (Broken.label (vk sk)) tr.erase →
    (vk sk).Invariant tr
:= by
  simp [vk, Bytes.invariant_pack, Vk.BytesPart.invariants]
  grind

end VkLemmas

section Definition

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def]

public
class SignPred where
  Pred: [Bytes.WellFormed.Def] → [Bytes.usage.Def] → [Bytes.label.Def] → Usage → Bytes → Bytes → ProofTrace → Prop

public
class SignPred.Lawful [Bytes.Invariants.Def] [SignPred] where
  pred_mono:
    [Bytes.WellFormed.mono.Proof] → [Bytes.usage.mono.Proof] → [Bytes.label.mono.Proof] →
    ∀ skUsg vk msg tr1 tr2,
      vk.WellFormed tr1 →
      msg.WellFormed tr1 →
      tr1 ≤ tr2 →
      SignPred.Pred skUsg vk msg tr1 →
      SignPred.Pred skUsg vk msg tr2

grind_pattern SignPred.Lawful.pred_mono => tr1 ≤ tr2, SignPred.Pred skUsg vk msg tr1

public
theorem SignPred.Lawful.pred_mono_fast
  [Bytes.Invariants.Def] [SignPred] [SignPred.Lawful] [Bytes.Invariants.Lawful]
  (skUsg: Usage) (vk msg: Bytes) (tr1 tr2: ProofTrace)
  : vk.Invariant tr1 →
    msg.Invariant tr1 →
    tr1 ≤ tr2 →
    SignPred.Pred skUsg vk msg tr1 →
    SignPred.Pred skUsg vk msg tr2
:= by grind

grind_pattern [grind_mono] SignPred.Lawful.pred_mono_fast => tr1 ≤ tr2, SignPred.Pred skUsg vk msg tr1

variable [Bytes.Has Signature'.BytesPart.Functor]

public
def Sign.BytesPart.invariants [SignPred]: Bytes.Invariants.Part Sign.BytesPart.Functor where
  WellFormed := fun {sk, nonce, msg} rec tr =>
      (rec sk) tr ∧
      (rec nonce) tr ∧
      (rec msg) tr

  usage := fun {sk, nonce, msg} rec tr =>
    Usage.nothing

  label := fun {sk, nonce, msg} rec tr =>
    (rec msg) tr

  Invariant := fun {sk, nonce, msg} rec tr =>
      (rec sk) tr ∧
      (rec nonce) tr ∧
      (rec msg) tr ∧
      (
        (
          exists sk_usg,
          -- Honest case:
          -- - the key has the usage of signature key
          sk.HasUsage sk_usg tr ∧
          sk_usg.type = "SigKey" ∧
          -- - the custom (protocol-specific) invariant hold (authentication)
          SignPred.Pred sk_usg (vk sk) msg tr ∧
          -- - the nonce is more secret than the signature key
          --   (this is because the standard EUF-CMA security assumption on signatures
          --   do not have any guarantees when the nonce is leaked to the attacker,
          --   in practice knowing the nonce used to sign a message
          --   can be used to obtain the private key,
          --   hence this restriction)
          (sk.label tr).CanFlow (nonce.label tr) tr.erase ∧
          -- - the nonce has the correct usage (for the same reason as above)
          -- nonce `has_usage tr` SigNonce
          True
        ) ∨ (
          -- Attacker case:
          -- the attacker knows the signature key.
          -- The message is not required to be known by the attacker:
          -- the EUF-CMA security assumption on signatures doesn't guarantee
          -- that in case of signature forgeries.
          (sk.label tr).CanFlow Label.pub tr.erase
        )
      )

variable [ExecTrace.Has Broken.TracePart.Exec]

public
theorem Sign.BytesPart.invariantsLawful [Bytes.Invariants.Def] [Bytes.Invariants.Has Vk.BytesPart.invariants] [SignPred] [SignPred.Lawful]: Bytes.Invariants.Part.Lawful Sign.BytesPart.invariants where
  invariant_mono := by
    intro _ _ _ _ x rec tr1 tr2
    cases x
    simp_all [BytesPart.invariants, DY.ALaCarte.FunctorSizeOf.sizeOf]
    -- TODO: grind set
    grind [vk.wellFormed]

end Definition

#combine [Bytes.Has BytesPart.Functor] [SignPred] [ExecTrace.Has Broken.TracePart.Exec] into
  Bytes.Invariants,
  Bytes.Invariants.Lawful [Bytes.Invariants.Has Vk.BytesPart.invariants] [SignPred.Lawful]
from
  Vk,
  Sign

end Invariants

-- Temporarly close the namespace to define Bytes.SignKeyHasUsage' and Bytes.signKeyLabel'
end Signature'

section ExtractSignKey

variable [Bytes.Def] [Bytes.Has Signature'.BytesPart.Functor]

noncomputable
def Signature'.extractSignKey (vk: Bytes): Option Bytes :=
  match vk.view? Signature'.Vk.BytesPart.Functor with
  | some { sk } =>
    some sk
  | none => none

theorem Signature'.vk_extractSignKey (b: Bytes):
  match extractSignKey b with
  | none => True
  | some sk => b = Signature'.vk sk
:= by
  simp [extractSignKey, Signature'.vk]
  grind

variable [ExecTrace.Def] [ProofTrace.Def]

theorem Signature'.extractSignKey.preservesWellFormed
  [ExecTrace.Has Signature'.Broken.TracePart.Exec] [Bytes.Invariants.Def] [Signature'.SignPred] [Bytes.Invariants.Has Signature'.BytesPart.invariants]
: ExtractPreservesWellFormed extractSignKey
:= by
  simp [ExtractPreservesWellFormed]
  grind [Signature'.vk_extractSignKey, Signature'.vk.wellFormed]

public
def Bytes.SignKeyHasUsage'
  [Bytes.Invariants.Def]
  (vk: Bytes) (skUsg: Usage) (tr: ProofTrace): Prop
:=
  Bytes.XXXHasUsage Signature'.extractSignKey vk skUsg tr

public
theorem Bytes.signKeyHasUsage'_vk
  [Bytes.Invariants.Def]
  (sk: Bytes) (skUsg: Usage) (tr: ProofTrace)
  : (Signature'.vk sk).SignKeyHasUsage' skUsg tr = sk.HasUsage skUsg tr
:= by
  simp [Bytes.SignKeyHasUsage', Bytes.XXXHasUsage, Signature'.extractSignKey, Signature'.vk]
  grind

grind_pattern Bytes.signKeyHasUsage'_vk => (Signature'.vk sk).SignKeyHasUsage' skUsg tr

public
theorem Bytes.SignKeyHasUsage'.mono
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [ExecTrace.Has Signature'.Broken.TracePart.Exec]
  [Signature'.SignPred] [Bytes.Invariants.Has Signature'.BytesPart.invariants]
  (b: Bytes) (usg: Usage) (tr1 tr2: ProofTrace)
  : b.WellFormed tr1 →
    tr1 ≤ tr2 →
    b.SignKeyHasUsage' usg tr1 →
    b.SignKeyHasUsage' usg tr2
:= by
  simp [Bytes.SignKeyHasUsage']
  apply Bytes.XXXHasUsage.mono Signature'.extractSignKey Signature'.extractSignKey.preservesWellFormed

grind_pattern Bytes.SignKeyHasUsage'.mono => tr1 ≤ tr2, b.SignKeyHasUsage' usg tr1

public
theorem Bytes.SignKeyHasUsage'.mono_fast
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [ExecTrace.Has Signature'.Broken.TracePart.Exec]
  [Signature'.SignPred] [Bytes.Invariants.Has Signature'.BytesPart.invariants]
  (b: Bytes) (usg: Usage) (tr1 tr2: ProofTrace)
  : b.Invariant tr1 →
    tr1 ≤ tr2 →
    b.SignKeyHasUsage' usg tr1 →
    b.SignKeyHasUsage' usg tr2
:= by grind

grind_pattern [grind_mono] Bytes.SignKeyHasUsage'.mono_fast => tr1 ≤ tr2, b.SignKeyHasUsage' usg tr1

public
noncomputable
def Bytes.signKeyLabel'
  [Bytes.Invariants.Def]
  (vk: Bytes) (tr: ProofTrace): Label
:=
  Bytes.xxxLabel Signature'.extractSignKey vk tr

public
theorem Bytes.signKeyLabel'_vk
  [Bytes.Invariants.Def]
  [ExecTrace.Has Signature'.Broken.TracePart.Exec]
  [Signature'.SignPred] [Bytes.Invariants.Has Signature'.BytesPart.invariants]
  (sk: Bytes) (tr: ProofTrace)
  : (Signature'.vk sk).signKeyLabel' tr = sk.label tr
:= by
  simp [Bytes.signKeyLabel', Bytes.xxxLabel, Signature'.extractSignKey, Signature'.vk]
  grind

grind_pattern Bytes.signKeyLabel'_vk => (Signature'.vk sk).signKeyLabel' tr

public
theorem Bytes.signKeyLabel'.mono
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [ExecTrace.Has Signature'.Broken.TracePart.Exec]
  [Signature'.SignPred] [Bytes.Invariants.Has Signature'.BytesPart.invariants]
  (b: Bytes) (tr1 tr2: ProofTrace)
  : b.WellFormed tr1 →
    tr1 ≤ tr2 →
    b.signKeyLabel' tr1 = b.signKeyLabel' tr2
:= by
  simp [Bytes.signKeyLabel']
  apply Bytes.xxxLabel.mono Signature'.extractSignKey Signature'.extractSignKey.preservesWellFormed

grind_pattern Bytes.signKeyLabel'.mono => tr1 ≤ tr2, b.signKeyLabel' tr1

public
theorem Bytes.signKeyLabel'.mono_fast
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [ExecTrace.Has Signature'.Broken.TracePart.Exec]
  [Signature'.SignPred] [Bytes.Invariants.Has Signature'.BytesPart.invariants]
  (b: Bytes) (tr1 tr2: ProofTrace)
  : b.Invariant tr1 →
    tr1 ≤ tr2 →
    b.signKeyLabel' tr1 = b.signKeyLabel' tr2
:= by grind

grind_pattern [grind_mono] Bytes.signKeyLabel'.mono_fast => tr1 ≤ tr2, b.signKeyLabel' tr1

end ExtractSignKey

namespace Signature'

section Invariants

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def] [Bytes.Has BytesPart.Functor]
variable [ExecTrace.Has Broken.TracePart.Exec]
variable [SignPred]
variable [Bytes.Invariants.Def]
variable [Bytes.Invariants.Has BytesPart.invariants]

@[simp]
public
theorem sign.wellFormed
  (sk nonce msg: Bytes) (tr: ProofTrace)
  : (sign sk nonce msg).WellFormed tr = (
      sk.WellFormed tr ∧
      nonce.WellFormed tr ∧
      msg.WellFormed tr
    )
:= by
  simp [sign, Bytes.wellFormed_pack, Sign.BytesPart.invariants]

@[simp]
public
theorem sign.label
  (sk nonce msg: Bytes) (tr: ProofTrace)
  : (sign sk nonce msg).label tr = msg.label tr
:= by
  simp [sign, Bytes.label_pack, Sign.BytesPart.invariants]

@[simp]
public
theorem sign.invariant
  (sk nonce msg: Bytes) (sk_usg: Usage) (tr: ProofTrace)
  : (
      sk.Invariant tr ∧
      nonce.Invariant tr ∧
      msg.Invariant tr ∧
      sk.HasUsage sk_usg tr ∧
      --nonce `has_usage tr` SigNonce /\
      (sk.label tr).CanFlow (nonce.label tr) tr.erase ∧
      (
        (
          sk_usg.type = "SigKey" ∧
          SignPred.Pred sk_usg (vk sk) msg tr
        ) ∨ (
          (sk.label tr).CanFlow Label.pub tr.erase
        )
      )
    ) →
    (sign sk nonce msg).Invariant tr
:= by
  have := vk.wellFormed sk tr
  simp [sign, Bytes.invariant_pack, Sign.BytesPart.invariants]
  grind

@[simp]
public
theorem verify.invariant
  (vk msg sig: Bytes) (skUsg: Usage) (tr: ProofTrace)
  : vk.Invariant tr →
    msg.Invariant tr →
    sig.Invariant tr →
    vk.SignKeyHasUsage' skUsg tr →
    verify vk msg sig → (
      (
        skUsg.type = "SigKey" →
        SignPred.Pred skUsg vk msg tr
      ) ∨ (
        (vk.signKeyLabel' tr).CanFlow Label.pub tr.erase
      )
    )
:= by
  simp [verify]
  split
  · rename_i sk nonce msg heq
    have := Bytes.pack_view? Sign.BytesPart.Functor sig
    simp only [heq] at this
    subst this
    have: ({sk}: Vk.BytesPart.Functor Bytes).pack = CanSign.vk sk := rfl
    have := Bytes.hasUsage_inj sk skUsg
    simp_all [Bytes.invariant_pack, Sign.BytesPart.invariants]
    grind
  · simp

end Invariants

section HoareTriples

variable [Bytes.Def] [Bytes.Has BytesPart.Functor]

public
instance
  [ExecTrace.Def] [ProofTrace.Def]
  [ExecTrace.Has Broken.TracePart.Exec]
  [SignPred]
  [Bytes.Invariants.Def] [Bytes.Invariants.Has BytesPart.invariants]
  (sk: Bytes)
  : HoareTriplePure
    (vk sk)
    (fun tr =>
      sk.Invariant tr ∧
      (sk.label tr).CanFlow (Broken.label (vk sk)) tr.erase
    )
    (fun res tr =>
      res.Invariant tr ∧
      res.label tr = Label.pub
      -- and usage
    )
where
  pf := by
    grind [vk.invariant, vk.label]

public
instance
  (sk nonce msg: Bytes)
  : HasGhostArgumentType (sign sk nonce msg) Usage
where
  dummy := ()

public
instance
  [ExecTrace.Def] [ProofTrace.Def]
  [ExecTrace.Has Broken.TracePart.Exec]
  [SignPred]
  [Bytes.Invariants.Def] [Bytes.Invariants.Has BytesPart.invariants]
  (sk nonce msg: Bytes) (skUsg: Usage)
  : HoareTriplePureGhost
    (sign sk nonce msg)
    (skUsg)
    (fun tr =>
      sk.Invariant tr ∧
      nonce.Invariant tr ∧
      msg.Invariant tr ∧
      sk.HasUsage skUsg tr ∧
      --nonce `has_usage tr` SigNonce /\
      (sk.label tr).CanFlow (nonce.label tr) tr.erase ∧
      (
        (
          skUsg.type = "SigKey" ∧
          SignPred.Pred skUsg (vk sk) msg tr
        ) ∨ (
          (sk.label tr).CanFlow Label.pub tr.erase
        )
      )
    )
    (fun res tr =>
      res.Invariant tr ∧
      res.label tr = msg.label tr
    )
where
  pf := by
    simp only [sign.label]
    grind [sign.invariant sk nonce msg skUsg]

public
instance
  (vkey msg sig: Bytes): HasGhostArgumentType (verify vkey msg sig) Usage
where
  dummy := ()

public
instance
  [ExecTrace.Def] [ProofTrace.Def]
  [ExecTrace.Has Broken.TracePart.Exec]
  [SignPred]
  [Bytes.Invariants.Def] [Bytes.Invariants.Has BytesPart.invariants]
  (vkey msg sig: Bytes) (skUsg: Usage)
  : HoareTriplePureGhost
    (verify vkey msg sig)
    (skUsg: Usage)
    (fun tr =>
      vkey.Invariant tr ∧
      msg.Invariant tr ∧
      sig.Invariant tr ∧
      vkey.SignKeyHasUsage' skUsg tr
    )
    (fun res tr =>
      res → (
        (
          skUsg.type = "SigKey" →
          SignPred.Pred skUsg vkey msg tr
        ) ∨ (
          (vkey.signKeyLabel' tr).CanFlow Label.pub tr.erase
        )
      )
    )
where
  pf := by
    grind [verify.invariant vkey msg sig skUsg]

end HoareTriples

section AttackerKnowledgeTheorem

variable [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
variable [Bytes.Def] [Bytes.Invariants.Def]
variable [Bytes.Has BytesPart.Functor]
variable [ExecTrace.Has Broken.TracePart.Exec]
variable [SignPred]
variable [Bytes.Invariants.Has BytesPart.invariants]

-- Preserve publishability

public
instance: Bytes.publishable_of_attackerKnows.Part vk.attackerKnows where
  pf := by
    simp only [vk.attackerKnows]
    intro out tr h_tr ⟨sk, ⟨ h_out, h_sk ⟩⟩
    subst h_out
    simp_all [Bytes.Publishable]
    grind [vk.invariant, Label.canFlow_trans]

public
instance: Bytes.publishable_of_attackerKnows.Part sign.attackerKnows where
  pf := by
    simp only [sign.attackerKnows]
    intro out tr h_tr ⟨sk, nonce, msg, ⟨ h_out, h_inputs ⟩⟩
    subst h_out
    simp_all [Bytes.Publishable]
    simp [sign, Bytes.invariant_pack, Sign.BytesPart.invariants]
    grind

end AttackerKnowledgeTheorem
section AttackerKnowledgeTheorem

#combine [Bytes.Has BytesPart.Functor] [ExecTrace.Has Broken.TracePart.Exec] [SignPred] [Bytes.Invariants.Has BytesPart.invariants] into Bytes.publishable_of_attackerKnows.merge from
  vk,
  sign

end AttackerKnowledgeTheorem

namespace Broken

variable [Bytes.Def] [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def] [Bytes.Invariants.Def]
variable [Bytes.Has Signature'.BytesPart.Functor]
variable [ExecTrace.Has Broken.TracePart.Exec]
variable [SignPred]
variable [Bytes.Invariants.Has Signature'.BytesPart.invariants]

@[instance]
theorem vkInvert.proof (pk: Bytes)
  : HoareTriple
    (vkInvert pk)
    (fun tr => tr.erase.EventLogged ({brokenVk := pk}: Broken.BrokenVkEvent) ∧ pk.Publishable tr)
    (fun sk tr => sk.Publishable tr)
:= by
  apply HoareTriple.mk
  dsimp only [Triple, wp, OptionT.run]
  intro tr h_pk h_tr
  split
  · grind
  rename_i sk _
  have: pk = vk sk := by grind [vk_vkInvert pk]
  have h: (vk sk).Publishable tr := by grind
  simp only [vk, Bytes.Publishable] at h
  simp only [Bytes.invariant_pack, Signature'.Vk.BytesPart.invariants] at h
  simp only [Label.CanFlow, Broken.label, Broken.ThisVkHasBeenBroken] at h
  simp only [Bytes.Publishable]
  grind

public
instance: ProtocolEvent.EventInv (BrokenVkEvent) where
  Invariant _ _ := True

#combine into
  ProofTrace,
  Trace.Invariant,
  Trace.publishable_of_baseAttackerKnows,
from ProtocolEvent Broken.BrokenVkEvent

variable [Bytes.Invariants.Lawful]
variable [ExecTrace.Has Network.TracePart.Exec]
variable [ProofTrace.Has Broken.TracePart.Proof] [ProofTrace.Has Network.TracePart.Proof]
variable [Trace.Invariant.Has Network.TracePart.Proof]
variable [Trace.Invariant.Has Broken.TracePart.Proof]

@[instance]
theorem breakVk.proof (msgHandle: Nat)
  : HoareTriple
    (breakVk msgHandle)
    (fun _ => True)
    (fun _ _ => True)
:= by
  unfold breakVk
  step
  step by simp [ProtocolEvent.EventInv.Invariant]
  step
  step
  grind

public instance: Trace.invariant_of_reachable.Part breakVk.transitionSystem := .mk (fun (msgHandle) => breakVk.proof msgHandle)

end Broken

end DY.Signature'
