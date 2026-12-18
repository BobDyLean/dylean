module

public import DY.Bytes
public import DY.Trace
public import DY.Misc.Instances
public import DY.Trace.Manipulation -- HoareTriplePure
public import DY.Actions.ProtocolEvent
public import DY.Actions.Network
public import DY.Meta

namespace DY.DiffieHellman'

public
class CanDh (Bytes: Type u) where
  dhPk: (sk: Bytes) → Bytes
  dh: (pk: Bytes) → (sk: Bytes) → Bytes

export CanDh (dhPk)
export CanDh (dh)

section Constructors

namespace DhPk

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

-- workaround for lean4#11708
theorem BytesPart.Functor.sizeOf_eq
  [Bytes.Def]
  (x: BytesView BytesPart.Functor)
  : DY.ALaCarte.FunctorSizeOf.sizeOf x = sizeOf x.sk
:= by
  cases x
  simp [DY.ALaCarte.FunctorSizeOf.sizeOf]

grind_pattern BytesPart.Functor.sizeOf_eq => DY.ALaCarte.FunctorSizeOf.sizeOf x

end DhPk

namespace Dh

public
structure BytesPart.Functor (Bytes: Type) where
  pk: Bytes
  sk: Bytes

public
instance: ALaCarte.FunctorSizeOf BytesPart.Functor where
  sizeOf | {pk, sk} => sizeOf pk + sizeOf sk

public
instance: ALaCarte.Representable BytesPart.Functor where
  CtorId := Unit
  ctors | () => { Data := Unit, nRec := 2 }

  toRepr | {pk, sk} => {
    id := ()
    data := ()
    as := #v[pk, sk]
  }
  fromRepr
  | {id, data, as} =>
    let pk := as[0]
    let sk := as[1]
    { pk, sk }
  fromRepr_toRepr | {pk, sk} => by rfl
  toRepr_fromRepr
  | {id, data, as} => by
    simp_all <;> grind
  sizeOf_eq | {pk, sk} => by simp +arith [ALaCarte.FunctorSizeOf.sizeOf]

public instance: ALaCarte.RepresentableDecidableEq BytesPart.Functor where
public instance: ALaCarte.RepresentableOrd BytesPart.Functor where
public instance: Bytes.Part BytesPart.Functor where

public
def BytesPart.length [Bytes.Def]: Bytes.length.Part BytesPart.Functor :=
  fun _ _ =>
    32

end Dh

combine% part Bytes, Bytes.length from
  DhPk,
  Dh,

public
abbrev DhPk.BytesPart.Functor.pack [Bytes.Def] [Bytes has% DhPk] (x: DhPk.BytesPart.Functor Bytes) := BytesView.pack x

public
abbrev Dh.BytesPart.Functor.pack [Bytes.Def] [Bytes has% Dh] (x: Dh.BytesPart.Functor Bytes) := BytesView.pack x

variable [Bytes.Def] [Bytes has% DiffieHellman']

public
instance: CanDh Bytes where
  dhPk sk :=
    ({sk}: DhPk.BytesPart.Functor Bytes).pack

  dh pk sk :=
    match pk.view? DhPk.BytesPart.Functor with
    | some { sk := sk2 } =>
      if sk ≤ sk2 then
        ({sk := sk, pk := ({sk := sk2}: DhPk.BytesPart.Functor Bytes).pack}: Dh.BytesPart.Functor Bytes).pack
      else
        ({sk := sk2, pk := ({sk := sk}: DhPk.BytesPart.Functor Bytes).pack}: Dh.BytesPart.Functor Bytes).pack
    | none =>
      ({sk, pk}: Dh.BytesPart.Functor Bytes).pack

public
theorem dh_comm
  (sk1 sk2: Bytes)
  : dh (dhPk sk1) sk2 = dh (dhPk sk2) sk1
:= by
  simp only [dhPk, dh, BytesView.view?_pack]
  grind

grind_pattern dh_comm => dh (dhPk sk1) sk2, dh (dhPk sk2) sk1

end Constructors

section AttackerKnowledge

public
def dhPk.attackerKnows [Bytes.Def] [Bytes has% DiffieHellman']: Bytes.AttackerKnows.Part BytesPart.Functor where
  Pred p out :=
    ∃ sk,
      out = dhPk sk ∧
      p sk

public
def dh.attackerKnows [Bytes.Def] [Bytes has% DiffieHellman']: Bytes.AttackerKnows.Part BytesPart.Functor where
  Pred p out :=
    ∃ pk sk,
      out = dh pk sk ∧
      p pk ∧
      p sk

combine% part [Bytes has% DiffieHellman'] : Bytes.AttackerKnows +merge from
  dhPk,
  dh,

variable [Bytes.Def] [Bytes has% DiffieHellman']
variable [ExecTrace.Def] [Trace.BaseAttackerKnows.Def]
variable [Bytes.AttackerKnows.Def] [Bytes.AttackerKnows has% DiffieHellman']

public
theorem attackerKnows_dhPk
  (sk: Bytes) (tr: ExecTrace)
  : sk.AttackerKnows tr →
    (dhPk sk).AttackerKnows tr
:= by
  intro h_inp
  apply Bytes.AttackerKnows.of_operation dhPk.attackerKnows
  simp only [dhPk.attackerKnows]
  grind

public
theorem attackerKnows_dh
  (pk sk: Bytes) (tr: ExecTrace)
  : pk.AttackerKnows tr →
    sk.AttackerKnows tr →
    (dh pk sk).AttackerKnows tr
:= by
  intro h_pk h_sk
  apply Bytes.AttackerKnows.of_operation dh.attackerKnows
  simp only [dh.attackerKnows]
  grind

end AttackerKnowledge

namespace Broken

variable [Bytes.Def]

-- not exposed to the attacker through attacker knowledge,
-- but through a Traceful function
public
def dhPkInvert [Bytes has% DiffieHellman'] (pk: Bytes): Err Bytes :=
  match pk.view? DhPk.BytesPart.Functor with
  | some { sk } => some sk
  | none => none

public
theorem dhPkInvert_dhPk
  [Bytes has% DiffieHellman']
  (sk: Bytes)
  : dhPkInvert (dhPk sk) = some sk
:= by
  simp only [dhPk, dhPkInvert]
  grind

public
theorem dhPk_dhPkInvert
  [Bytes has% DiffieHellman']
  (pk: Bytes)
  : match dhPkInvert pk with
    | none => True
    | some sk => dhPk sk = pk
:= by
  simp only [dhPk, dhPkInvert]
  grind

public
structure BrokenDhEvent where
  brokenPk: Bytes

combine% part ExecTrace, Trace.BaseAttackerKnows from ProtocolEvent BrokenDhEvent

variable [ExecTrace.Def] [ExecTrace has% Broken]

public
def ThisDhPkHasBeenBroken (brokenPk: Bytes) (tr: ExecTrace): Prop :=
  tr.EventLogged ({brokenPk}: BrokenDhEvent)

theorem ThisDhPkHasBeenBroken.mono
  (brokenPk: Bytes) (tr1 tr2: ExecTrace)
  : tr1 ≤ tr2 →
    ThisDhPkHasBeenBroken brokenPk tr1 →
    ThisDhPkHasBeenBroken brokenPk tr2
:= by
  simp only [ThisDhPkHasBeenBroken]
  grind

grind_pattern ThisDhPkHasBeenBroken.mono => tr1 ≤ tr2, ThisDhPkHasBeenBroken brokenPk tr1

public
def OneDhPkHasBeenBroken (tr: ExecTrace): Prop :=
  ∃ brokenPk, ThisDhPkHasBeenBroken brokenPk tr

theorem OneDhPkHasBeenBroken.mono
  (tr1 tr2: ExecTrace)
  : tr1 ≤ tr2 →
    OneDhPkHasBeenBroken tr1 →
    OneDhPkHasBeenBroken tr2
:= by
  simp only [OneDhPkHasBeenBroken]
  grind

grind_pattern OneDhPkHasBeenBroken.mono => tr1 ≤ tr2, OneDhPkHasBeenBroken tr1

@[expose]
public
def label (brokenPk: Bytes): Label where
  IsCorrupt tr := ThisDhPkHasBeenBroken brokenPk tr

variable [Bytes has% DiffieHellman']
variable [ExecTrace has% Network]

public
def breakDhPk (msgHandle: Nat): Traceful Nat := do
  let pk ← Network.receiveMessage msgHandle
  ProtocolEvent.logEvent ({brokenPk := pk}: BrokenDhEvent)
  let sk ← dhPkInvert pk
  let handle ← Network.sendMessage sk
  return handle

@[expose]
public
def breakDhPk.transitionSystem: TransitionSystem := .make (fun handle => breakDhPk handle)

end Broken

section Invariants

section Definition

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def] [Bytes has% DiffieHellman']
variable [ExecTrace has% Broken]

public
def DhPk.BytesPart.invariants: Bytes.Invariants.Part DhPk.BytesPart.Functor where
  WellFormed := fun {sk := sk} rec tr =>
    (rec sk) tr

  usage := fun {sk := sk} rec tr =>
    Usage.nothing

  label := fun {sk := sk} rec tr =>
    Label.pub

  Invariant := fun {sk := sk} rec tr =>
    (sk.label tr).CanFlow (Broken.label (dhPk sk)) tr.erase ∧
    (rec sk) tr

public
theorem DhPk.BytesPart.invariantsLawful [Bytes.Invariants.Def]: Bytes.Invariants.Part.Lawful DhPk.BytesPart.invariants where

end Definition

section DhPkLemmas

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def] [Bytes has% DiffieHellman']
variable [ExecTrace has% Broken]

variable [Bytes.Invariants.Def] [Bytes.Invariants has% DhPk]

@[simp]
public
theorem dhPk.wellFormed
  (sk: Bytes) (tr: ProofTrace)
  :
    (dhPk sk).WellFormed tr = sk.WellFormed tr
:= by
  simp [dhPk, Bytes.wellFormed_pack, DhPk.BytesPart.invariants]

@[simp]
public
theorem dhPk.label
  (sk: Bytes) (tr: ProofTrace)
  : (dhPk sk).label tr = Label.pub
:= by
  simp [dhPk, Bytes.label_pack, DhPk.BytesPart.invariants]

@[simp]
public
theorem dhPk.invariant
  (sk: Bytes) (tr: ProofTrace)
  :
    sk.Invariant tr →
    (sk.label tr).CanFlow (Broken.label (dhPk sk)) tr.erase →
    (dhPk sk).Invariant tr
:= by
  simp [dhPk, Bytes.invariant_pack, DhPk.BytesPart.invariants]
  grind

end DhPkLemmas

section Definition

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def] [Bytes has% DiffieHellman']
variable [ExecTrace has% Broken]

public
def Dh.BytesPart.invariants: Bytes.Invariants.Part Dh.BytesPart.Functor where
  WellFormed := fun {pk, sk} rec tr =>
      (rec pk) tr ∧
      (rec sk) tr

  usage := fun {pk, sk} rec tr =>
    Usage.nothing

  label := fun {pk, sk} rec tr =>
    match _: pk.view? DhPk.BytesPart.Functor with
    | none => Label.pub
    | some {sk := sk2} =>
      Label.join ((rec sk) tr) ((rec sk2) tr)

  Invariant := fun {pk, sk} rec tr =>
      (rec pk) tr ∧
      (rec sk) tr

public
theorem Dh.BytesPart.invariantsLawful [Bytes.Invariants.Def] [Bytes.Invariants has% DhPk]: Bytes.Invariants.Part.Lawful Dh.BytesPart.invariants where
  label_mono := by
    intro _ x rec tr1 tr2
    cases x
    simp_all [DhPk.BytesPart.invariants, BytesPart.invariants, DY.ALaCarte.FunctorSizeOf.sizeOf] <;> grind

end Definition

combine% part [Bytes has% DiffieHellman'] [ExecTrace has% Broken] :
  Bytes.Invariants,
  Bytes.Invariants.Lawful [Bytes.Invariants has% DhPk]
from
  DhPk,
  Dh,

end Invariants

-- Temporarly close the namespace to define Bytes.dhSkLabel'
end DiffieHellman'

section ExtractDhSk

variable [Bytes.Def]
variable [Bytes has% DiffieHellman']

noncomputable
def DiffieHellman'.extractDhSk (pk: Bytes): Option Bytes :=
  match pk.view? DiffieHellman'.DhPk.BytesPart.Functor with
  | some { sk } =>
    some sk
  | none => none

theorem DiffieHellman'.dhPk_extractDhSk (b: Bytes):
  match extractDhSk b with
  | none => True
  | some sk => b = DiffieHellman'.dhPk sk
:= by
  simp [extractDhSk, DiffieHellman'.dhPk]
  grind

variable [ExecTrace.Def] [ProofTrace.Def]
variable [ExecTrace has% DiffieHellman'.Broken]

theorem DiffieHellman'.extractDhSk.preservesWellFormed
  [Bytes.Invariants.Def] [Bytes.Invariants has% DiffieHellman']
: ExtractPreservesWellFormed extractDhSk
:= by
  simp [ExtractPreservesWellFormed]
  grind [DiffieHellman'.dhPk_extractDhSk, DiffieHellman'.dhPk.wellFormed]

public
noncomputable
def Bytes.dhSkLabel'
  [Bytes.Invariants.Def]
  (pk: Bytes) (tr: ProofTrace): Label
:=
  Bytes.xxxLabel DiffieHellman'.extractDhSk pk tr

public
theorem Bytes.dhSkLabel'_dhPk
  [Bytes.Invariants.Def]
  [Bytes.Invariants has% DiffieHellman']
  (sk: Bytes) (tr: ProofTrace)
  : (DiffieHellman'.dhPk sk).dhSkLabel' tr = sk.label tr
:= by
  simp [Bytes.dhSkLabel', Bytes.xxxLabel, DiffieHellman'.extractDhSk, DiffieHellman'.dhPk]
  grind

grind_pattern Bytes.dhSkLabel'_dhPk => (DiffieHellman'.dhPk sk).dhSkLabel' tr

public
theorem Bytes.dhSkLabel'.mono
  [Bytes.Invariants.Def]
  [Bytes.Invariants has% DiffieHellman']
  [Bytes.label.mono.Proof]
  (b: Bytes) (tr1 tr2: ProofTrace)
  :
    b.WellFormed tr1 →
    tr1 ≤ tr2 →
    b.dhSkLabel' tr1 = b.dhSkLabel' tr2
:= by
  simp [Bytes.dhSkLabel']
  apply Bytes.xxxLabel.mono DiffieHellman'.extractDhSk DiffieHellman'.extractDhSk.preservesWellFormed

grind_pattern Bytes.dhSkLabel'.mono => tr1 ≤ tr2, b.dhSkLabel' tr1

public
theorem Bytes.dhSkLabel'.mono_fast
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [Bytes.Invariants has% DiffieHellman']
  (b: Bytes) (tr1 tr2: ProofTrace)
  :
    b.Invariant tr1 →
    tr1 ≤ tr2 →
    b.dhSkLabel' tr1 = b.dhSkLabel' tr2
:= by grind

grind_pattern [grind_mono] Bytes.dhSkLabel'.mono_fast => tr1 ≤ tr2, b.dhSkLabel' tr1

end ExtractDhSk

namespace DiffieHellman'
section Invariants

variable [ExecTrace.Def] [ProofTrace.Def]
variable [Bytes.Def] [Bytes has% DiffieHellman']
variable [ExecTrace has% Broken]
variable [Bytes.Invariants.Def] [Bytes.Invariants has% DiffieHellman']

@[simp]
public
theorem dh.wellFormed
  (pk sk: Bytes) (tr: ProofTrace)
  : (dh pk sk).WellFormed tr = (pk.WellFormed tr ∧ sk.WellFormed tr)
:= by
  simp only [dh]
  split
  · rename_i sk2 heq
    have: pk = dhPk sk2 := by simp_all [dhPk]; grind [dhPk]
    split
    all_goals
      simp [Dh.BytesPart.invariants, DhPk.BytesPart.invariants]
      grind [dhPk.wellFormed]
  · simp [Dh.BytesPart.invariants]

@[simp]
public
theorem dh.label
  (pk sk: Bytes) (tr: ProofTrace)
  : (dh pk sk).label tr = Label.join (pk.dhSkLabel' tr) (sk.label tr)
:= by
  simp only [dh]
  split
  · split
    all_goals
      simp only [Bytes.label_pack, Dh.BytesPart.invariants, Bytes.dhSkLabel', Bytes.xxxLabel, extractDhSk]
      grind
  · simp only [Bytes.label_pack, Dh.BytesPart.invariants, Bytes.dhSkLabel', Bytes.xxxLabel, extractDhSk]
    grind

@[simp]
public
theorem dh.invariant
  (pk sk: Bytes) (tr: ProofTrace)
  : (
      pk.Invariant tr ∧
      sk.Invariant tr ∧
      (sk.label tr).CanFlow (Broken.label (dhPk sk)) tr.erase
    ) → (
      (dh pk sk).Invariant tr
    )
:= by
  simp only [dh]
  split
  · rename_i sk2 heq
    have h_pk: pk = ({ sk := sk2 }: BytesView DhPk.BytesPart.Functor).pack := by grind
    subst h_pk
    split
    · simp [Dh.BytesPart.invariants, DhPk.BytesPart.invariants]
      grind
    · simp [Dh.BytesPart.invariants, DhPk.BytesPart.invariants]
      grind
  · simp [Dh.BytesPart.invariants]
    grind

end Invariants

section HoareTriples

variable [Bytes.Def] [Bytes has% DiffieHellman']
variable [ExecTrace.Def] [ProofTrace.Def]
variable [ExecTrace has% Broken]
variable [Bytes.Invariants.Def] [Bytes.Invariants has% DiffieHellman']

public
instance
  (sk: Bytes)
  : HoareTriplePure
    (dhPk sk)
    (fun tr =>
      sk.Invariant tr ∧
      (sk.label tr).CanFlow (Broken.label (dhPk sk)) tr.erase
    )
    (fun res tr =>
      res.Invariant tr ∧
      res.label tr = Label.pub
      -- and usage
    )
  where
    pf := by
      grind [dhPk.invariant, dhPk.label]

public
instance
  (pk sk: Bytes)
  : HoareTriplePure
    (dh pk sk)
    (fun tr =>
      sk.Invariant tr ∧
      (sk.label tr).CanFlow (Broken.label (dhPk sk)) tr.erase ∧
      pk.Publishable tr
      -- and usage
    )
    (fun res tr =>
      res.Invariant tr ∧
      res.label tr = Label.join (sk.label tr) (pk.dhSkLabel' tr)
      -- and usage
    )
  where
    pf := by
      grind [dh.invariant, dh.label]

end HoareTriples

section AttackerKnowledgeTheorem

variable [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
variable [Bytes.Def] [Bytes.Invariants.Def]
variable [Bytes has% DiffieHellman']
variable [ExecTrace has% Broken]
variable [Bytes.Invariants has% DiffieHellman']

public
instance: Bytes.publishable_of_attackerKnows.Part dhPk.attackerKnows where
  pf := by
    simp only [dhPk.attackerKnows]
    intro out tr h_tr ⟨sk, ⟨ h_out, h_sk ⟩⟩
    subst h_out
    simp_all [Bytes.Publishable]
    grind [dhPk.invariant, Label.canFlow_trans]

public
instance: Bytes.publishable_of_attackerKnows.Part dh.attackerKnows where
  pf := by
    simp only [dh.attackerKnows]
    intro out tr h_tr ⟨pk, sk, ⟨ h_out, h_inputs ⟩⟩
    subst h_out
    simp_all [Bytes.Publishable]
    grind [dh.invariant, Label.canFlow_trans]

end AttackerKnowledgeTheorem
section AttackerKnowledgeTheorem

combine% part [Bytes has% DiffieHellman'] [ExecTrace has% Broken] [Bytes.Invariants has% DiffieHellman'] : Bytes.publishable_of_attackerKnows +merge from
  dhPk,
  dh

end AttackerKnowledgeTheorem

namespace Broken

variable [Bytes.Def] [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def] [Bytes.Invariants.Def]
variable [Bytes has% DiffieHellman']
variable [ExecTrace has% Broken]
variable [Bytes.Invariants has% DiffieHellman']

@[instance]
theorem dhPkInvert.proof (pk: Bytes)
  : HoareTriple
    (dhPkInvert pk)
    (fun tr => tr.erase.EventLogged ({brokenPk := pk}: Broken.BrokenDhEvent) ∧ pk.Publishable tr)
    (fun sk tr => sk.Publishable tr)
:= by
  apply HoareTriple.mk
  dsimp only [Triple, wp, OptionT.run]
  intro tr h_pk h_tr
  split
  · grind
  rename_i sk _
  have: pk = dhPk sk := by grind [dhPk_dhPkInvert pk]
  have h: (dhPk sk).Publishable tr := by grind
  simp only [dhPk, Bytes.Publishable] at h
  simp only [Bytes.invariant_pack, DiffieHellman'.DhPk.BytesPart.invariants] at h
  simp only [Label.CanFlow, Broken.label, Broken.ThisDhPkHasBeenBroken] at h
  simp only [Bytes.Publishable]
  grind

public
instance: ProtocolEvent.EventInv (BrokenDhEvent) where
  Invariant _ _ := True

combine% part
  ProofTrace,
  Trace.Invariant,
  Trace.publishable_of_baseAttackerKnows
    [ExecTrace has% Broken] [ProofTrace has% Broken] [Trace.Invariant has% Broken]
from ProtocolEvent Broken.BrokenDhEvent

variable [Bytes.Invariants.Lawful]
variable [ExecTrace has% Network]
variable [ProofTrace has% Broken] [ProofTrace has% Network]
variable [Trace.Invariant has% Network]
variable [Trace.Invariant has% Broken]

@[instance]
theorem breakDhPk.proof (msgHandle: Nat)
  : HoareTriple
    (breakDhPk msgHandle)
    (fun _ => True)
    (fun _ _ => True)
:= by
  unfold breakDhPk
  step
  step by simp [ProtocolEvent.EventInv.Invariant]
  step
  step
  grind

public instance: Trace.invariant_of_reachable.Part breakDhPk.transitionSystem := .mk (fun (msgHandle) => breakDhPk.proof msgHandle)

end Broken

end DY.DiffieHellman'
