module

import DY.Meta.Step
import DY.Meta.Utils
public import Examples.SignedDH.Specification
import all Examples.SignedDH.Specification

namespace DY.Example.SignedDH

open DY.Comparse

-- Future work: the following section is boilerplate that could be meta-programmed
public section ProofTraceConfig

class HasProofTrace extends HasExecTrace where
  [traceProof: ProofTrace.Def]
  [traceProof0: ProofTrace.Has Network.TracePart.Proof]
  [traceProof1: ProofTrace.Has Random.TracePart.Proof]
  [traceProof2: ProofTrace.Has (ProtocolEvent.TracePart.Proof SignedDH.SignedDhEvent)]
  [traceProof3: ProofTrace.Has (PersistentLocalState.CompromisableState.TracePart.Proof SignedDH.ClientInitiateState)]
  [traceProof4: ProofTrace.Has (PersistentLocalState.CompromisableState.TracePart.Proof SignedDH.ClientFinishState)]
  [traceProof5: ProofTrace.Has (PersistentLocalState.CompromisableState.TracePart.Proof SignedDH.ServerFinishState)]
  [traceProof6: ProofTrace.Has (LongTermKeys.TracePart.Proof "SignedDH PKI")]

attribute [reducible, scoped instance] HasProofTrace.traceProof
attribute [reducible, scoped instance] HasProofTrace.traceProof0
attribute [reducible, scoped instance] HasProofTrace.traceProof1
attribute [reducible, scoped instance] HasProofTrace.traceProof2
attribute [reducible, scoped instance] HasProofTrace.traceProof3
attribute [reducible, scoped instance] HasProofTrace.traceProof4
attribute [reducible, scoped instance] HasProofTrace.traceProof5
attribute [reducible, scoped instance] HasProofTrace.traceProof6

end ProofTraceConfig

public section BytesInvariants

variable [HasProofTrace]

def clientLabel
  (me: Participant) (xPk: Bytes)
  : Label
where
  IsCorrupt tr := ClientEphemeralStateCompromised me xPk tr

def serverLabel
  (me: Participant) (yPk: Bytes)
  : Label
where
  IsCorrupt tr := ServerEphemeralStateCompromised me yPk tr

structure LongTermKeyUsage where
  principal: Participant

instance : ParseableSerializable LongTermKeyUsage := .mk <|
  .triviallyIsomorphic
    (.string)
    (fun principal => { principal })
    (fun { principal := principal } => principal)


@[grind]
def mkLongTermKeyUsage (me: Participant): Usage := {
  type := "SigKey",
  tag := "SignedDH PKI",
  data := serialize ({ principal := me }: LongTermKeyUsage)
}

@[grind inj]
theorem mkLongTermKeyUsage_injective:
  Function.Injective mkLongTermKeyUsage
  := by
    simp [Function.Injective, mkLongTermKeyUsage]
    grind

instance SignedDHSignPred
  : Signature.SignPred
where
  Pred skUsg _vk msg tr :=
    ∃ server, skUsg = mkLongTermKeyUsage server ∧ (
      match parse msg with
      | none => False
      | some (msg: SigInput) => (
        ∃ ySk,
          msg.yPk = DiffieHellman.dhPk ySk ∧
          ySk.label tr = serverLabel server msg.yPk ∧
          tr.erase.EventLogged (SignedDhEvent.serverFinish server msg.xPk msg.yPk (Hash.hash (DiffieHellman.dh msg.xPk ySk)))
      )
    )

instance
  [Bytes.Invariants.Def]
  [Bytes.Invariants.Has DiffieHellman.DhPk.BytesPart.invariants]
  [Bytes.Invariants.Has Literal.BytesPart.invariants]
  [Bytes.Invariants.Has Concat.BytesPart.invariants]
  : Signature.SignPred.Lawful
where
  pred_mono := by
    intro _ _ _ _ _ _ _ _ _ _ _
    intro ⟨ server, h ⟩
    exists server
    grind [DiffieHellman.dhPk.wellFormed]

end BytesInvariants

-- Future work: the following section is boilerplate that could be meta-programmed
public section BytesInvariantsConfig

class HasBytesInvariants extends HasProofTrace where
  [bytesInv: Bytes.Invariants.Def]
  [bytesInvProof: Bytes.Invariants.Lawful]
  [bytesInv0: Bytes.Invariants.Has Random.BytesPart.invariants]
  [bytesInv1: Bytes.Invariants.Has Literal.BytesPart.invariants]
  [bytesInv2: Bytes.Invariants.Has Concat.BytesPart.invariants]
  [bytesInv3: Bytes.Invariants.Has Hash.BytesPart.invariants]
  [bytesInv4: Bytes.Invariants.Has Signature.BytesPart.invariants]
  [bytesInv5: Bytes.Invariants.Has DiffieHellman.BytesPart.invariants]

attribute [reducible, scoped instance] HasBytesInvariants.bytesInv
attribute [           scoped instance] HasBytesInvariants.bytesInvProof
attribute [           scoped instance] HasBytesInvariants.bytesInv0
attribute [           scoped instance] HasBytesInvariants.bytesInv1
attribute [           scoped instance] HasBytesInvariants.bytesInv2
attribute [           scoped instance] HasBytesInvariants.bytesInv3
attribute [           scoped instance] HasBytesInvariants.bytesInv4
attribute [           scoped instance] HasBytesInvariants.bytesInv5

end BytesInvariantsConfig

public section TraceInvariant

variable [HasBytesInvariants]

instance ClientInitiateStateInv : PersistentLocalState.CompromisableLocalStateInv ClientInitiateState
where
  Invariant me st tr :=
    let { xPk, xSk } := st
    xPk = DiffieHellman.dhPk xSk ∧
    xPk.Publishable tr ∧
    xSk.Invariant tr ∧
    xSk.label tr = clientLabel me xPk
  invariant_mono := by grind
  knowableBy_of_invariant participant state tr := by
    have: (clientLabel participant state.xPk).CanFlow (PersistentLocalState.label participant state) tr.erase := by
      cases state
      simp [Label.CanFlow, clientLabel, ClientEphemeralStateCompromised]
      grind
    grind [Label.canFlow_trans]

-- for monotonicity
theorem ClientInitiateState.invariant_of_localStateInv
  (participant: Participant) (st: ClientInitiateState)
  : PersistentLocalState.LocalStateInv.Invariant participant st tr → (
      st.xSk.Invariant tr ∧
      st.xPk.Invariant tr
    )
:= by
  simp [PersistentLocalState.LocalStateInv.Invariant]
  grind

grind_pattern [grind_mono] ClientInitiateState.invariant_of_localStateInv => PersistentLocalState.LocalStateInv.Invariant participant st tr

instance ClientFinishStateInv : PersistentLocalState.CompromisableLocalStateInv ClientFinishState
where
  Invariant me st tr :=
    let { xPk, kC } := st
    xPk.Publishable tr ∧
    kC.Invariant tr ∧
    (kC.label tr).CanFlow (clientLabel me xPk) tr.erase
  invariant_mono := by grind
  knowableBy_of_invariant participant state tr := by
    have: (clientLabel participant state.xPk).CanFlow (PersistentLocalState.label participant state) tr.erase := by
      cases state
      simp [Label.CanFlow, clientLabel, ClientEphemeralStateCompromised]
      grind
    grind [Label.canFlow_trans]

instance ServerFinishStateInv : PersistentLocalState.CompromisableLocalStateInv ServerFinishState
where
  Invariant me st tr :=
    let { yPk, kS } := st
    yPk.Publishable tr ∧
    kS.Invariant tr ∧
    (kS.label tr).CanFlow (serverLabel me yPk) tr.erase
  invariant_mono := by grind
  knowableBy_of_invariant participant state tr := by
    have: (serverLabel participant state.yPk).CanFlow (PersistentLocalState.label participant state) tr.erase := by
      cases state
      simp [Label.CanFlow, serverLabel, ServerEphemeralStateCompromised]
      grind
    grind [Label.canFlow_trans]

@[grind]
instance : LongTermKeys.ProofConfig "SignedDH PKI" mkLongTermKeyUsage (LongTermKeys.label "SignedDH PKI")
where
  IsLongTermPublicKey who vk tr :=
    vk.Publishable tr ∧
    vk.signKeyLabel tr = LongTermKeys.label "SignedDH PKI" who vk ∧
    vk.SignKeyHasUsage (mkLongTermKeyUsage who) tr

  isLongTermPublicKey_of_invariant := by
    simp_all [Bytes.Publishable]
    grind

instance SignedDhEventInv : ProtocolEvent.EventInv (SignedDhEvent)
where
  Invariant tr ev :=
    match ev with
    | SignedDhEvent.clientInitiate client xPk => (
      xPk.Invariant tr ∧
      xPk.dhSkLabel tr = clientLabel client xPk
    )
    | SignedDhEvent.serverFinish server xPk yPk kS => (
      kS.Invariant tr ∧
      xPk.Invariant tr ∧
      kS.label tr = (serverLabel server yPk).join (xPk.dhSkLabel tr)
    )
    | SignedDhEvent.clientFinish client server xPk yPk kC => (
      (
        tr.erase.EventLogged (SignedDhEvent.serverFinish server xPk yPk kC) ∧
        kC.Invariant tr ∧
        kC.label tr = (clientLabel client xPk).join (serverLabel server yPk)
      ) ∨ (∃ spk, (LongTermKeys.label "SignedDH PKI" server spk).IsCorrupt tr.erase)
    )

end TraceInvariant

-- Future work: the following section is boilerplate that could be meta-programmed
public section TraceInvariantConfig

class HasTraceInvariant extends HasBytesInvariants where
  [traceInv: Trace.Invariant.Def]
  [traceInv0: Trace.Invariant.Has Network.TracePart.Proof]
  [traceInv1: Trace.Invariant.Has Random.TracePart.Proof]
  [traceInv2: Trace.Invariant.Has (ProtocolEvent.TracePart.Proof SignedDH.SignedDhEvent)]
  [traceInv3: Trace.Invariant.Has (PersistentLocalState.CompromisableState.TracePart.Proof SignedDH.ClientInitiateState)]
  [traceInv4: Trace.Invariant.Has (PersistentLocalState.CompromisableState.TracePart.Proof SignedDH.ClientFinishState)]
  [traceInv5: Trace.Invariant.Has (PersistentLocalState.CompromisableState.TracePart.Proof SignedDH.ServerFinishState)]
  [traceInv6: Trace.Invariant.Has (LongTermKeys.TracePart.Proof "SignedDH PKI")]
  [attBaseThm: Trace.publishable_of_baseAttackerKnows.Proof]
  [attThm: Bytes.publishable_of_attackerKnows.Proof]

attribute [reducible, scoped instance] HasTraceInvariant.traceInv
attribute [           scoped instance] HasTraceInvariant.traceInv0
attribute [           scoped instance] HasTraceInvariant.traceInv1
attribute [           scoped instance] HasTraceInvariant.traceInv2
attribute [           scoped instance] HasTraceInvariant.traceInv3
attribute [           scoped instance] HasTraceInvariant.traceInv4
attribute [           scoped instance] HasTraceInvariant.traceInv5
attribute [           scoped instance] HasTraceInvariant.traceInv6
attribute [           scoped instance] HasTraceInvariant.attBaseThm
attribute [           scoped instance] HasTraceInvariant.attThm

end TraceInvariantConfig

public section Proofs

variable [HasTraceInvariant]

attribute [local grind] ProtocolEvent.EventInv.Invariant
attribute [local grind] SignedDhEventInv
attribute [local grind] ClientInitiateStateInv
attribute [local grind] ClientFinishStateInv
attribute [local grind] ServerFinishStateInv
attribute [local grind] Signature.SignPred.Pred
attribute [local grind] SignedDHSignPred
attribute [local grind] PersistentLocalState.LocalStateInv.Invariant
attribute [local grind] PersistentLocalState.CompromisableLocalStateInv.toLocalStateInv
attribute [local grind] LongTermKeys.IsLongTermPublicKey
attribute [local grind] LongTermKeys.IsLongTermSecretKey

@[instance]
theorem Client.initiate.proof (me: Participant):
  HoareTriple
    (Client.initiate me)
    (fun _ => True)
    (fun _ _ => True)
:= by
  unfold Client.initiate
  step with ⟨ fun xSk => clientLabel me (DiffieHellman.dhPk xSk), Usage.nothing ⟩
  step
  step
  step by
    simp only [PersistentLocalState.LocalStateInv.Invariant]
    grind
  step
  step
  grind

@[instance]
theorem Server.receive.proof (me: Participant) (skHandle: Nat) (msgHandle: Nat):
  HoareTriple
    (Server.receive me skHandle msgHandle)
    (fun _ => True)
    (fun _ _ => True)
:= by
  unfold Server.receive
  step
  step
  step_intro
  step
  step with ⟨ fun ySk => serverLabel me (DiffieHellman.dhPk ySk), Usage.nothing ⟩
  step
  hoist
  step
  step
  step with ⟨ fun _ => Label.secret, Usage.nothing ⟩
  hoist
  step_intro
  step_intro -- interesting stuff: we will prove things on `sig` later on, because we need to log the event before
  step
  step_let sig with ⟨ mkLongTermKeyUsage me ⟩
  step by
    simp only [PersistentLocalState.LocalStateInv.Invariant]
    grind
  step by
    have: sig_msg.Publishable tr := by grind -- TODO how to infer this automatically?
    grind
  step
  grind

@[instance]
theorem Client.finish.proof (me: Participant) (server: Participant) (pkHandle: Nat) (msgHandle: Nat) (stHandle: Nat):
  HoareTriple
    (Client.finish me server pkHandle msgHandle stHandle)
    (fun _ => True)
    (fun _ _ => True)
:= by
  unfold Client.finish
  step
  step
  step
  split
  step
  step with ⟨ mkLongTermKeyUsage server ⟩ by
    simp_all only [PersistentLocalState.LocalStateInv.Invariant]
    grind
  hoist
  step by
    simp_all only [PersistentLocalState.LocalStateInv.Invariant]
    grind
  step
  step by
    simp_all only [PersistentLocalState.LocalStateInv.Invariant]
    grind
  step by
    simp_all only [PersistentLocalState.LocalStateInv.Invariant]
    grind
  grind

@[instance]
theorem ClientInitiateState.compromise.proof (stHandle: Nat): HoareTriple (ClientInitiateState.compromise stHandle) (fun _ => True) (fun _ _ => True)
:= by unfold ClientInitiateState.compromise; step; grind

@[instance]
theorem ClientFinishState.compromise.proof (stHandle: Nat): HoareTriple (ClientFinishState.compromise stHandle) (fun _ => True) (fun _ _ => True)
:= by unfold ClientFinishState.compromise; step; grind

@[instance]
theorem ServerFinishState.compromise.proof (stHandle: Nat): HoareTriple (ServerFinishState.compromise stHandle) (fun _ => True) (fun _ _ => True)
:= by unfold ServerFinishState.compromise; step; grind

end Proofs

section ReachabilityImpliesInvariant

variable [HasTraceInvariant]

public instance: Trace.invariant_of_reachable.Part Client.initiate.transitionSystem := .mk (fun me => Client.initiate.proof me)
public instance: Trace.invariant_of_reachable.Part Server.receive.transitionSystem := .mk (fun (me, skHandle, msgHandle) => Server.receive.proof me skHandle msgHandle)
public instance: Trace.invariant_of_reachable.Part Client.finish.transitionSystem := .mk (fun (me, server, pkHandle, msgHandle, stHandle) => Client.finish.proof me server pkHandle msgHandle stHandle)
public instance: Trace.invariant_of_reachable.Part ClientInitiateState.compromise.transitionSystem := .mk (fun (stHandle) => ClientInitiateState.compromise.proof stHandle)
public instance: Trace.invariant_of_reachable.Part ClientFinishState.compromise.transitionSystem := .mk (fun (stHandle) => ClientFinishState.compromise.proof stHandle)
public instance: Trace.invariant_of_reachable.Part ServerFinishState.compromise.transitionSystem := .mk (fun (stHandle) => ServerFinishState.compromise.proof stHandle)

#combine into Trace.invariant_of_reachable from
  Network,
  Random,
  LongTermKeys "SignedDH PKI",
  Client.initiate,
  Server.receive,
  Client.finish,
  ClientInitiateState.compromise,
  ClientFinishState.compromise,
  ServerFinishState.compromise,

end ReachabilityImpliesInvariant

end DY.Example.SignedDH
