module

import DY.Meta
public import Examples.SignedDHKEM.Specification
import all Examples.SignedDHKEM.Specification

namespace DY.Example.SignedDHKEM

open DY.Comparse

-- Future work: the following section is boilerplate that could be meta-programmed
public section ProofTraceConfig

class HasProofTrace extends HasExecTrace where
  [traceProof: ProofTrace.Def]
  [traceProof0: ProofTrace.Has Network.TracePart.Proof]
  [traceProof1: ProofTrace.Has Random.TracePart.Proof]
  [traceProof2: ProofTrace.Has (ProtocolEvent.TracePart.Proof SignedDhKemEvent)]
  [traceProof3: ProofTrace.Has (PersistentLocalState.CompromisableState.TracePart.Proof ClientInitiateDhState)]
  [traceProof4: ProofTrace.Has (PersistentLocalState.CompromisableState.TracePart.Proof ClientInitiateKemState)]
  [traceProof5: ProofTrace.Has (PersistentLocalState.CompromisableState.TracePart.Proof ClientFinishState)]
  [traceProof6: ProofTrace.Has (PersistentLocalState.CompromisableState.TracePart.Proof ServerFinishState)]
  [traceProof7: ProofTrace.Has (LongTermKeys.TracePart.Proof "SignedDHKEM PKI")]
  [traceProof8: ProofTrace.Has (KEM.Broken.TracePart.Proof)]
  [traceProof9: ProofTrace.Has (DiffieHellman'.Broken.TracePart.Proof)]
  [traceProof10: ProofTrace.Has (Signature'.Broken.TracePart.Proof)]

attribute [reducible, scoped instance] HasProofTrace.traceProof
attribute [reducible, scoped instance] HasProofTrace.traceProof0
attribute [reducible, scoped instance] HasProofTrace.traceProof1
attribute [reducible, scoped instance] HasProofTrace.traceProof2
attribute [reducible, scoped instance] HasProofTrace.traceProof3
attribute [reducible, scoped instance] HasProofTrace.traceProof4
attribute [reducible, scoped instance] HasProofTrace.traceProof5
attribute [reducible, scoped instance] HasProofTrace.traceProof6
attribute [reducible, scoped instance] HasProofTrace.traceProof7
attribute [reducible, scoped instance] HasProofTrace.traceProof8
attribute [reducible, scoped instance] HasProofTrace.traceProof9
attribute [reducible, scoped instance] HasProofTrace.traceProof10

end ProofTraceConfig

public section BytesInvariants

variable [HasProofTrace]

def clientDhLabel
  (me: Participant) (xPk: Bytes)
  : Label
where
  IsCorrupt tr := ClientEphemeralDhStateCompromised me xPk tr


def clientKemLabel
  (me: Participant) (zPk: Bytes)
  : Label
where
  IsCorrupt tr := ClientEphemeralKemStateCompromised me zPk tr

def serverLabel
  (me: Participant) (xPk yPk zPk: Bytes)
  : Label
where
  IsCorrupt tr := ServerEphemeralStateCompromised me xPk yPk zPk tr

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
  tag := "SignedDHKEM PKI",
  data := serialize ({ principal := me }: LongTermKeyUsage)
}

@[grind inj]
theorem mkLongTermKeyUsage_injective:
  Function.Injective mkLongTermKeyUsage
  := by
    simp [Function.Injective, mkLongTermKeyUsage]
    grind

instance SignedDHKEMSignPred
  : Signature'.SignPred
where
  Pred skUsg _vk msg tr :=
    ∃ server, skUsg = mkLongTermKeyUsage server ∧ (
      match parse msg with
      | none => False
      | some (msg: SigInput) => (
        ∃ ySk entropy,
          let dhss := DiffieHellman'.dh msg.xPk ySk
          let encapResult := KEM.kemEncap msg.zPk entropy
          msg.yPk = DiffieHellman'.dhPk ySk ∧
          ySk.label tr = (serverLabel server msg.xPk msg.yPk msg.zPk).join (DiffieHellman'.Broken.label msg.yPk) ∧
          msg.ct = encapResult.fst ∧
          entropy.WellFormed tr ∧
          entropy.label tr = (serverLabel server msg.xPk msg.yPk msg.zPk).join (msg.zPk.kemSkLabel tr) ∧
          tr.erase.EventLogged (SignedDhKemEvent.serverFinish server msg.xPk msg.yPk msg.zPk (Hash.hash (Concat.concat dhss encapResult.snd)))
      )
    )

instance
  [Bytes.Invariants.Def]
  [Bytes.Invariants.Has DiffieHellman'.DhPk.BytesPart.invariants]
  [Bytes.Invariants.Has Literal.BytesPart.invariants]
  [Bytes.Invariants.Has Concat.BytesPart.invariants]
  [Bytes.Invariants.Has KEM.BytesPart.invariants]
  : Signature'.SignPred.Lawful
where
  pred_mono := by
    intro _ _ _ _ _ _ _ _ _ _ _
    intro ⟨ server, h ⟩
    exists server
    grind [DiffieHellman'.dhPk.wellFormed]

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
  [bytesInv4: Bytes.Invariants.Has Signature'.BytesPart.invariants]
  [bytesInv5: Bytes.Invariants.Has DiffieHellman'.BytesPart.invariants]
  [bytesInv6: Bytes.Invariants.Has KEM.BytesPart.invariants]

attribute [reducible, scoped instance] HasBytesInvariants.bytesInv
attribute [           scoped instance] HasBytesInvariants.bytesInvProof
attribute [           scoped instance] HasBytesInvariants.bytesInv0
attribute [           scoped instance] HasBytesInvariants.bytesInv1
attribute [           scoped instance] HasBytesInvariants.bytesInv2
attribute [           scoped instance] HasBytesInvariants.bytesInv3
attribute [           scoped instance] HasBytesInvariants.bytesInv4
attribute [           scoped instance] HasBytesInvariants.bytesInv5
attribute [           scoped instance] HasBytesInvariants.bytesInv6

end BytesInvariantsConfig

public section TraceInvariant

variable [HasBytesInvariants]

instance ClientInitiateDhStateInv : PersistentLocalState.CompromisableLocalStateInv ClientInitiateDhState
where
  Invariant me st tr :=
    let { xPk, xSk } := st
    xPk = DiffieHellman'.dhPk xSk ∧
    xPk.Publishable tr ∧
    xSk.Invariant tr ∧
    xSk.label tr = (clientDhLabel me xPk).join (DiffieHellman'.Broken.label xPk)
  invariant_mono := by grind
  knowableBy_of_invariant participant state tr := by
    have: ((clientDhLabel participant state.xPk).join (DiffieHellman'.Broken.label state.xPk)).CanFlow (PersistentLocalState.label participant state) tr.erase := by
      cases state
      simp [Label.CanFlow, clientDhLabel, ClientEphemeralDhStateCompromised]
      grind
    grind [Label.canFlow_trans]

-- for monotonicity
theorem ClientInitiateDhState.invariant_of_localStateInv
  (participant: Participant) (st: ClientInitiateDhState)
  : PersistentLocalState.LocalStateInv.Invariant participant st tr → (
      st.xSk.Invariant tr ∧
      st.xPk.Invariant tr
    )
:= by
  simp [PersistentLocalState.LocalStateInv.Invariant]
  grind

grind_pattern [grind_mono] ClientInitiateDhState.invariant_of_localStateInv => PersistentLocalState.LocalStateInv.Invariant participant st tr

instance ClientInitiateKemStateInv : PersistentLocalState.CompromisableLocalStateInv ClientInitiateKemState
where
  Invariant me st tr :=
    let { zPk, zSk } := st
    zPk = KEM.kemPk zSk ∧
    zPk.Publishable tr ∧
    zSk.Invariant tr ∧
    zSk.label tr = (clientKemLabel me zPk).join (KEM.Broken.label zPk)
  invariant_mono := by grind
  knowableBy_of_invariant participant state tr := by
    have: ((clientKemLabel participant state.zPk).join (KEM.Broken.label state.zPk)).CanFlow (PersistentLocalState.label participant state) tr.erase := by
      cases state
      simp [Label.CanFlow, clientKemLabel, ClientEphemeralKemStateCompromised]
      grind
    grind [Label.canFlow_trans]

-- for monotonicity
theorem ClientInitiateKemState.invariant_of_localStateInv
  (participant: Participant) (st: ClientInitiateKemState)
  : PersistentLocalState.LocalStateInv.Invariant participant st tr → (
      st.zSk.Invariant tr ∧
      st.zPk.Invariant tr
    )
:= by
  simp [PersistentLocalState.LocalStateInv.Invariant]
  grind

grind_pattern [grind_mono] ClientInitiateKemState.invariant_of_localStateInv => PersistentLocalState.LocalStateInv.Invariant participant st tr


instance ClientFinishStateInv : PersistentLocalState.CompromisableLocalStateInv ClientFinishState
where
  Invariant me st tr :=
    let { xPk, zPk, kC } := st
    xPk.Publishable tr ∧
    zPk.Publishable tr ∧
    kC.Invariant tr ∧
    (kC.label tr).CanFlow ((clientDhLabel me xPk).meet (clientKemLabel me zPk)) tr.erase
  invariant_mono := by grind
  knowableBy_of_invariant participant state tr := by
    have: ((clientDhLabel participant state.xPk).meet (clientKemLabel participant state.zPk)).CanFlow (PersistentLocalState.label participant state) tr.erase := by
      cases state
      simp [Label.CanFlow, clientDhLabel, clientKemLabel, ClientEphemeralDhStateCompromised, ClientEphemeralKemStateCompromised, PersistentLocalState.isCorrupt_label]
      grind
    grind [Label.canFlow_trans]

instance ServerFinishStateInv : PersistentLocalState.CompromisableLocalStateInv ServerFinishState
where
  Invariant me st tr :=
    let { xPk, yPk, zPk, kS } := st
    xPk.Publishable tr ∧
    yPk.Publishable tr ∧
    zPk.Publishable tr ∧
    kS.Invariant tr ∧
    (kS.label tr).CanFlow (serverLabel me xPk yPk zPk) tr.erase
  invariant_mono := by grind
  knowableBy_of_invariant participant state tr := by
    have: (serverLabel participant state.xPk state.yPk state.zPk).CanFlow (PersistentLocalState.label participant state) tr.erase := by
      cases state
      simp [Label.CanFlow, serverLabel, ServerEphemeralStateCompromised]
      grind
    grind [Label.canFlow_trans]

def mkLongTermKeyLabel (p: Participant) (vk: Bytes): Label :=
  (LongTermKeys.label "SignedDHKEM PKI" p vk).join (Signature'.Broken.label vk)

@[grind]
instance : LongTermKeys.ProofConfig "SignedDHKEM PKI" mkLongTermKeyUsage mkLongTermKeyLabel
where
  IsLongTermPublicKey who vk tr :=
    vk.Publishable tr ∧
    vk.signKeyLabel' tr = mkLongTermKeyLabel who vk ∧
    vk.SignKeyHasUsage' (mkLongTermKeyUsage who) tr

  label_canFlow := by simp [mkLongTermKeyLabel]; grind

  isLongTermPublicKey_of_invariant := by
    simp_all [Bytes.Publishable]
    grind [Signature'.vk.invariant, mkLongTermKeyLabel]

instance SignedDhKemEventInv : ProtocolEvent.EventInv (SignedDhKemEvent)
where
  Invariant tr ev :=
    match ev with
    | .clientInitiate client xPk _zPk => (
      xPk.Invariant tr ∧
      xPk.dhSkLabel' tr = (clientDhLabel client xPk).join (DiffieHellman'.Broken.label xPk)
    )
    | .serverFinish server xPk yPk zPk kS => (
      kS.Invariant tr ∧
      xPk.Invariant tr ∧
      kS.label tr = (((serverLabel server xPk yPk zPk).join (DiffieHellman'.Broken.label yPk)).join (xPk.dhSkLabel' tr)).meet ((serverLabel server xPk yPk zPk).join (zPk.kemSkLabel tr))
    )
    | .clientFinish client server xPk yPk zPk kC => (
      (
        tr.erase.EventLogged (SignedDhKemEvent.serverFinish server xPk yPk zPk kC) ∧
        kC.Invariant tr ∧
        kC.label tr = (((clientDhLabel client xPk).join (DiffieHellman'.Broken.label xPk)).join ((serverLabel server xPk yPk zPk).join (DiffieHellman'.Broken.label yPk))).meet (((clientKemLabel client zPk).join (KEM.Broken.label zPk)).join (serverLabel server xPk yPk zPk))
      ) ∨ (∃ spk, (mkLongTermKeyLabel server spk).IsCorrupt tr.erase)
    )

end TraceInvariant

-- Future work: the following section is boilerplate that could be meta-programmed
public section TraceInvariantConfig

class HasTraceInvariant extends HasBytesInvariants where
  [traceInv: Trace.Invariant.Def]
  [traceInv0: Trace.Invariant.Has Network.TracePart.Proof]
  [traceInv1: Trace.Invariant.Has Random.TracePart.Proof]
  [traceInv2: Trace.Invariant.Has (ProtocolEvent.TracePart.Proof SignedDhKemEvent)]
  [traceInv3: Trace.Invariant.Has (PersistentLocalState.CompromisableState.TracePart.Proof ClientInitiateDhState)]
  [traceInv4: Trace.Invariant.Has (PersistentLocalState.CompromisableState.TracePart.Proof ClientInitiateKemState)]
  [traceInv5: Trace.Invariant.Has (PersistentLocalState.CompromisableState.TracePart.Proof ClientFinishState)]
  [traceInv6: Trace.Invariant.Has (PersistentLocalState.CompromisableState.TracePart.Proof ServerFinishState)]
  [traceInv7: Trace.Invariant.Has (LongTermKeys.TracePart.Proof "SignedDHKEM PKI")]
  [traceInv8: Trace.Invariant.Has KEM.Broken.TracePart.Proof]
  [traceInv9: Trace.Invariant.Has DiffieHellman'.Broken.TracePart.Proof]
  [traceInv10: Trace.Invariant.Has Signature'.Broken.TracePart.Proof]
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
attribute [           scoped instance] HasTraceInvariant.traceInv7
attribute [           scoped instance] HasTraceInvariant.traceInv8
attribute [           scoped instance] HasTraceInvariant.traceInv9
attribute [           scoped instance] HasTraceInvariant.traceInv10
attribute [           scoped instance] HasTraceInvariant.attBaseThm
attribute [           scoped instance] HasTraceInvariant.attThm

end TraceInvariantConfig

public section Proofs

variable [HasTraceInvariant]

attribute [local grind] ProtocolEvent.EventInv.Invariant
attribute [local grind] SignedDhKemEventInv
attribute [local grind] ClientInitiateDhStateInv
attribute [local grind] ClientInitiateKemStateInv
attribute [local grind] ClientFinishStateInv
attribute [local grind] ServerFinishStateInv
attribute [local grind] Signature'.SignPred.Pred
attribute [local grind] SignedDHKEMSignPred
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
  step with ⟨ fun xSk => (clientDhLabel me (DiffieHellman'.dhPk xSk)).join (DiffieHellman'.Broken.label (DiffieHellman'.dhPk xSk)), Usage.nothing ⟩
  step
  step with ⟨ fun zSk => (clientKemLabel me (KEM.kemPk zSk)).join (KEM.Broken.label (KEM.kemPk zSk)), Usage.nothing ⟩
  step
  step
  step by
    simp only [PersistentLocalState.LocalStateInv.Invariant]
    grind
  step by
    simp only [PersistentLocalState.LocalStateInv.Invariant]
    grind
  step
  step
  grind

instance (lhs rhs: Bytes):
  HoareTriplePure
    (Concat.concat lhs rhs)
    (fun tr =>
      lhs.Invariant tr ∧
      rhs.Invariant tr
    )
    (fun res tr =>
      res.Invariant tr ∧
      res.label tr = (lhs.label tr).meet (rhs.label tr)
    )
where
  pf tr pre := by simp_all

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
  step_intro
  step
  step with ⟨ fun ySk => (serverLabel me xPk (DiffieHellman'.dhPk ySk) zPk).join (DiffieHellman'.Broken.label (DiffieHellman'.dhPk ySk)), Usage.nothing ⟩
  step
  step
  step with ⟨ fun entropy => (serverLabel me xPk (DiffieHellman'.dhPk ySk) zPk).join (zPk.kemSkLabel tr), Usage.nothing ⟩
  step
  dsimp -zeta at *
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
    have: (dhss.label tr).CanFlow (ySk.label tr) tr.erase := by grind
    grind
  step by
    have: sig_msg.Publishable tr := by grind -- TODO how to infer this automatically?
    grind
  step
  grind

@[instance]
theorem Client.finish.proof (me: Participant) (server: Participant) (pkHandle: Nat) (msgHandle: Nat) (dhStHandle: Nat) (kemStHandle: Nat):
  HoareTriple
    (Client.finish me server pkHandle msgHandle dhStHandle kemStHandle)
    (fun _ => True)
    (fun _ _ => True)
:= by
  unfold Client.finish
  step
  step
  step
  split
  step
  split
  rename_i zPk zSk _
  step
  step with ⟨ mkLongTermKeyUsage server ⟩ by
    simp_all only [PersistentLocalState.LocalStateInv.Invariant]
    grind
  step by
    simp_all only [PersistentLocalState.LocalStateInv.Invariant]
    grind
  step by
    simp_all only [PersistentLocalState.LocalStateInv.Invariant]
    grind
  hoist
  step
  step
  step by
    simp_all only [PersistentLocalState.LocalStateInv.Invariant]
    simp only [ProtocolEvent.EventInv.Invariant]
    have:
      ∀ entropy,
        let (ct, ss) := KEM.kemEncap (KEM.kemPk zSk) entropy
        ss.label tr = entropy.label tr ∧
        KEM.kemDecap zSk ct = some ss
    := by
      intro entropy
      -- should these be grind patterns?
      have := KEM.kemEncap.label_snd (KEM.kemPk zSk) entropy
      have := KEM.kemDecap_kemEncap zSk entropy
      grind
    grind
  step by
    simp_all only [PersistentLocalState.LocalStateInv.Invariant, Label.CanFlow]
    grind
  grind

@[instance]
theorem ClientInitiateDhState.compromise.proof (stHandle: Nat): HoareTriple (ClientInitiateDhState.compromise stHandle) (fun _ => True) (fun _ _ => True)
:= by unfold ClientInitiateDhState.compromise; step; grind

@[instance]
theorem ClientInitiateKemState.compromise.proof (stHandle: Nat): HoareTriple (ClientInitiateKemState.compromise stHandle) (fun _ => True) (fun _ _ => True)
:= by unfold ClientInitiateKemState.compromise; step; grind

@[instance]
theorem ClientFinishState.compromise.proof (stHandle: Nat): HoareTriple (ClientFinishState.compromise stHandle) (fun _ => True) (fun _ _ => True)
:= by unfold ClientFinishState.compromise; step; grind

@[instance]
theorem ServerFinishState.compromise.proof (stHandle: Nat): HoareTriple (ServerFinishState.compromise stHandle) (fun _ => True) (fun _ _ => True)
:= by unfold ServerFinishState.compromise; step; grind

end Proofs

section ReachabilityImpliesInvariant

variable [HasTraceInvariant]

-- Future work: the following section is boilerplate that could be meta-programmed
section
public instance: Trace.invariant_of_reachable.Part Client.initiate.transitionSystem := .mk (fun me => Client.initiate.proof me)
public instance: Trace.invariant_of_reachable.Part Server.receive.transitionSystem := .mk (fun (me, skHandle, msgHandle) => Server.receive.proof me skHandle msgHandle)
public instance: Trace.invariant_of_reachable.Part Client.finish.transitionSystem := .mk (fun (me, server, pkHandle, msgHandle, dhStHandle, kemStHandle) => Client.finish.proof me server pkHandle msgHandle dhStHandle kemStHandle)
public instance: Trace.invariant_of_reachable.Part ClientInitiateDhState.compromise.transitionSystem := .mk (fun (stHandle) => ClientInitiateDhState.compromise.proof stHandle)
public instance: Trace.invariant_of_reachable.Part ClientInitiateKemState.compromise.transitionSystem := .mk (fun (stHandle) => ClientInitiateKemState.compromise.proof stHandle)
public instance: Trace.invariant_of_reachable.Part ClientFinishState.compromise.transitionSystem := .mk (fun (stHandle) => ClientFinishState.compromise.proof stHandle)
public instance: Trace.invariant_of_reachable.Part ServerFinishState.compromise.transitionSystem := .mk (fun (stHandle) => ServerFinishState.compromise.proof stHandle)
end

#combine into Trace.invariant_of_reachable from
  Network,
  Random,
  LongTermKeys "SignedDHKEM PKI",
  Client.initiate,
  Server.receive,
  Client.finish,
  ClientInitiateDhState.compromise,
  ClientInitiateKemState.compromise,
  ClientFinishState.compromise,
  ServerFinishState.compromise,
  KEM.Broken.breakKemPk,
  DiffieHellman'.Broken.breakDhPk,
  Signature'.Broken.breakVk,

end ReachabilityImpliesInvariant

end DY.Example.SignedDHKEM
