module

import DY.Meta
public import Examples.ACME.Specification
import all Examples.ACME.Specification

namespace DY.Example.ACME.WithoutDEO

open DY.Comparse

-- Future work: the following section is boilerplate that could be meta-programmed
public section ExecBytesConfig

class HasExecBytesWithoutDEO where
  [bytesFunc: Bytes.Def]
  [bytesFunc0: Bytes.Has Random.BytesPart.Functor]
  [bytesFunc1: Bytes.Has Literal.BytesPart.Functor]
  [bytesFunc2: Bytes.Has Concat.BytesPart.Functor]
  [bytesFunc3: Bytes.Has Signature.BytesPart.Functor]
  [bytesLen: Bytes.length.Def]
  [bytesLen0: Bytes.length.Has Random.BytesPart.length]
  [bytesLen1: Bytes.length.Has Literal.BytesPart.length]
  [bytesLen2: Bytes.length.Has Concat.BytesPart.length]
  [bytesLen3: Bytes.length.Has Signature.BytesPart.length]
  [att: Bytes.AttackerKnows.Def]
  [att0: Bytes.AttackerKnows.Has Random.attackerKnows]
  [att1: Bytes.AttackerKnows.Has Literal.attackerKnows]
  [att2: Bytes.AttackerKnows.Has Concat.attackerKnows]
  [att3: Bytes.AttackerKnows.Has Signature.attackerKnows]

attribute [reducible, scoped instance] HasExecBytesWithoutDEO.bytesFunc
attribute [reducible, scoped instance] HasExecBytesWithoutDEO.bytesFunc0
attribute [reducible, scoped instance] HasExecBytesWithoutDEO.bytesFunc1
attribute [reducible, scoped instance] HasExecBytesWithoutDEO.bytesFunc2
attribute [reducible, scoped instance] HasExecBytesWithoutDEO.bytesFunc3
attribute [reducible, scoped instance] HasExecBytesWithoutDEO.bytesLen
attribute [           scoped instance] HasExecBytesWithoutDEO.bytesLen0
attribute [           scoped instance] HasExecBytesWithoutDEO.bytesLen1
attribute [           scoped instance] HasExecBytesWithoutDEO.bytesLen2
attribute [           scoped instance] HasExecBytesWithoutDEO.bytesLen3
attribute [reducible, scoped instance] HasExecBytesWithoutDEO.att
attribute [           scoped instance] HasExecBytesWithoutDEO.att0
attribute [           scoped instance] HasExecBytesWithoutDEO.att1
attribute [           scoped instance] HasExecBytesWithoutDEO.att2
attribute [           scoped instance] HasExecBytesWithoutDEO.att3

instance [HasExecBytesWithoutDEO]: HasExecBytes where

end ExecBytesConfig

-- Future work: the following section is boilerplate that could be meta-programmed
public section ExecTraceConfig

-- same as HasExecTrace, but instead extends HasExecBytesWithoutDEO
class HasExecTraceWithoutDEO extends HasExecBytesWithoutDEO where
  [traceExec: ExecTrace.Def]
  [traceExec0: ExecTrace.Has Network.TracePart.Exec]
  [traceExec1: ExecTrace.Has Random.TracePart.Exec]
  [traceExec2: ExecTrace.Has (ProtocolEvent.TracePart.Exec AcmeEvent)]
  [traceExec3: ExecTrace.Has (PersistentLocalState.CompromisableState.TracePart.Exec OwnerKeyState)]
  [traceExec4: ExecTrace.Has (PersistentLocalState.CompromisableState.TracePart.Exec OwnerAddressState)]
  [traceExec5: ExecTrace.Has (PersistentLocalState.CompromisableState.TracePart.Exec LetsEncryptPendingChallengeState)]
  [traceExec6: ExecTrace.Has (PersistentGlobalState.CompromisableState.TracePart.Exec DnsEntry)]
  [traceExec7: ExecTrace.Has (LongTermKeys.TracePart.Exec "ACME PKI")]
  [attBase: Trace.BaseAttackerKnows.Def]

attribute [reducible, scoped instance] HasExecTraceWithoutDEO.traceExec
attribute [reducible, scoped instance] HasExecTraceWithoutDEO.traceExec0
attribute [reducible, scoped instance] HasExecTraceWithoutDEO.traceExec1
attribute [reducible, scoped instance] HasExecTraceWithoutDEO.traceExec2
attribute [reducible, scoped instance] HasExecTraceWithoutDEO.traceExec3
attribute [reducible, scoped instance] HasExecTraceWithoutDEO.traceExec4
attribute [reducible, scoped instance] HasExecTraceWithoutDEO.traceExec5
attribute [reducible, scoped instance] HasExecTraceWithoutDEO.traceExec6
attribute [reducible, scoped instance] HasExecTraceWithoutDEO.traceExec7
attribute [reducible, scoped instance] HasExecTraceWithoutDEO.attBase

instance [HasExecTraceWithoutDEO]: HasExecTrace where

end ExecTraceConfig

-- Future work: the following section is boilerplate that could be meta-programmed
public section ProofTraceConfig

class HasProofTrace extends HasExecTraceWithoutDEO where
  [traceProof: ProofTrace.Def]
  [traceProof0: ProofTrace.Has Network.TracePart.Proof]
  [traceProof1: ProofTrace.Has Random.TracePart.Proof]
  [traceProof2: ProofTrace.Has (ProtocolEvent.TracePart.Proof AcmeEvent)]
  [traceProof3: ProofTrace.Has (PersistentLocalState.CompromisableState.TracePart.Proof OwnerKeyState)]
  [traceProof4: ProofTrace.Has (PersistentLocalState.CompromisableState.TracePart.Proof OwnerAddressState)]
  [traceProof5: ProofTrace.Has (PersistentLocalState.CompromisableState.TracePart.Proof LetsEncryptPendingChallengeState)]
  [traceProof6: ProofTrace.Has (PersistentGlobalState.CompromisableState.TracePart.Proof DnsEntry)]
  [traceProof7: ProofTrace.Has (LongTermKeys.TracePart.Proof "ACME PKI")]

attribute [reducible, scoped instance] HasProofTrace.traceProof
attribute [reducible, scoped instance] HasProofTrace.traceProof0
attribute [reducible, scoped instance] HasProofTrace.traceProof1
attribute [reducible, scoped instance] HasProofTrace.traceProof2
attribute [reducible, scoped instance] HasProofTrace.traceProof3
attribute [reducible, scoped instance] HasProofTrace.traceProof4
attribute [reducible, scoped instance] HasProofTrace.traceProof5
attribute [reducible, scoped instance] HasProofTrace.traceProof6
attribute [reducible, scoped instance] HasProofTrace.traceProof7

end ProofTraceConfig

public section BytesInvariants

variable [HasProofTrace]

instance instSignPred
  : Signature.SignPred
where
  Pred _skUsg _vk _msg _tr := True

instance
  [Bytes.Invariants.Def]
  : Signature.SignPred.Lawful
where
  pred_mono := by simp [Signature.SignPred.Pred]

end BytesInvariants

-- Future work: the following section is boilerplate that could be meta-programmed
public section BytesInvariantsConfig

class HasBytesInvariants extends HasProofTrace where
  [bytesInv: Bytes.Invariants.Def]
  [bytesInvProof: Bytes.Invariants.Lawful]
  [bytesInv0: Bytes.Invariants.Has Random.BytesPart.invariants]
  [bytesInv1: Bytes.Invariants.Has Literal.BytesPart.invariants]
  [bytesInv2: Bytes.Invariants.Has Concat.BytesPart.invariants]
  [bytesInv3: Bytes.Invariants.Has Signature.BytesPart.invariants]

attribute [reducible, scoped instance] HasBytesInvariants.bytesInv
attribute [           scoped instance] HasBytesInvariants.bytesInvProof
attribute [           scoped instance] HasBytesInvariants.bytesInv0
attribute [           scoped instance] HasBytesInvariants.bytesInv1
attribute [           scoped instance] HasBytesInvariants.bytesInv2
attribute [           scoped instance] HasBytesInvariants.bytesInv3

end BytesInvariantsConfig

public section TraceInvariant

variable [HasBytesInvariants]

@[grind]
def sigAcmeUsage: Usage := {
  type := "SigKey",
  tag := "ACME PKI",
  data := none,
}

instance OwnerKeyStateInv : PersistentLocalState.CompromisableLocalStateInv OwnerKeyState
where
  Invariant me st tr :=
    let oSk := st.oSk
    oSk.Publishable tr ∧
    oSk.HasUsage sigAcmeUsage tr
  invariant_mono := by grind
  knowableBy_of_invariant participant state tr := by
    grind [Label.canFlow_trans]

theorem OwnerKeyState.invariant_of_localStateInv
  (participant: Participant) (st: OwnerKeyState) (tr: ProofTrace)
  : PersistentLocalState.LocalStateInv.Invariant participant st tr → (
      st.oSk.Invariant tr
    )
:= by
  simp [PersistentLocalState.LocalStateInv.Invariant]
  grind

instance OwnerAddressStateInv : PersistentLocalState.CompromisableLocalStateInv OwnerAddressState
where
  Invariant me st tr :=
    let { address, oSk } := st
    oSk.Publishable tr ∧
    oSk.HasUsage sigAcmeUsage tr ∧
    tr.erase.EventLogged (AcmeEvent.ownerRegisterAddress address (Signature.vk oSk))
  invariant_mono := by grind
  knowableBy_of_invariant participant state tr := by grind [Label.canFlow_trans]

instance LetsEncryptPendingChallengeStateInv : PersistentLocalState.CompromisableLocalStateInv LetsEncryptPendingChallengeState
where
  Invariant me st tr :=
    let { address, token } := st
    token.Publishable tr
  invariant_mono := by grind
  knowableBy_of_invariant participant state tr := by grind [Label.canFlow_trans]

theorem LetsEncryptPendingChallengeState.invariant_of_localStateInv
  (participant: Participant) (st: LetsEncryptPendingChallengeState) (tr: ProofTrace)
  : PersistentLocalState.LocalStateInv.Invariant participant st tr → (
      st.token.Invariant tr
    )
:= by
  simp [PersistentLocalState.LocalStateInv.Invariant]
  grind

instance DnsEntryInv : PersistentGlobalState.CompromisableGlobalStateInv DnsEntry
where
  Invariant st tr :=
    st.sig.Publishable tr ∧
    ∃ oSk nonce token,
      st.sig = Signature.sign oSk nonce token ∧
      tr.erase.EventLogged (AcmeEvent.ownerRegisterAddress st.address (Signature.vk oSk))
  invariant_mono := by grind
  knowableBy_of_invariant state tr := by grind [Label.canFlow_trans]

@[grind]
instance : LongTermKeys.ProofConfig "ACME PKI" (fun _ => sigAcmeUsage) (LongTermKeys.label "ACME PKI")
where
  IsLongTermPublicKey who vk tr :=
    vk.Publishable tr ∧
    vk.signKeyLabel tr = LongTermKeys.label "ACME PKI" who vk ∧
    vk.SignKeyHasUsage sigAcmeUsage tr

  isLongTermPublicKey_of_invariant := by
    simp_all [Bytes.Publishable]
    grind

instance AcmeEventInv : ProtocolEvent.EventInv AcmeEvent
where
  Invariant tr ev :=
    match ev with
    | .ownerRegisterAddress .. =>
      True
    | .letsEncryptAcceptAddress address oPk =>
      tr.erase.EventLogged (AcmeEvent.ownerRegisterAddress address oPk)

end TraceInvariant

-- Future work: the following section is boilerplate that could be meta-programmed
public section TraceInvariantConfig

class HasTraceInvariant extends HasBytesInvariants where
  [traceInv: Trace.Invariant.Def]
  [traceInv0: Trace.Invariant.Has Network.TracePart.Proof]
  [traceInv1: Trace.Invariant.Has Random.TracePart.Proof]
  [traceInv2: Trace.Invariant.Has (ProtocolEvent.TracePart.Proof AcmeEvent)]
  [traceInv3: Trace.Invariant.Has (PersistentLocalState.CompromisableState.TracePart.Proof OwnerKeyState)]
  [traceInv4: Trace.Invariant.Has (PersistentLocalState.CompromisableState.TracePart.Proof OwnerAddressState)]
  [traceInv5: Trace.Invariant.Has (PersistentLocalState.CompromisableState.TracePart.Proof LetsEncryptPendingChallengeState)]
  [traceInv6: Trace.Invariant.Has (PersistentGlobalState.CompromisableState.TracePart.Proof DnsEntry)]
  [traceInv7: Trace.Invariant.Has (LongTermKeys.TracePart.Proof "ACME PKI")]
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
attribute [           scoped instance] HasTraceInvariant.attBaseThm
attribute [           scoped instance] HasTraceInvariant.attThm

end TraceInvariantConfig

public section Proofs

variable [HasTraceInvariant]

@[instance]
theorem Owner.generateKeyPair.proof (owner: Participant):
  HoareTriple
    (Owner.generateKeyPair owner)
    (fun _ => True)
    (fun _ _ => True)
:= by
  unfold Owner.generateKeyPair
  step with ⟨ (fun _ => Label.pub), sigAcmeUsage ⟩
  step
  step
  step by simp only [PersistentLocalState.LocalStateInv.Invariant]; grind
  step
  grind

@[instance]
theorem Owner.claimAddress.proof (owner: Participant) (address: String) (oSkHandle: Nat):
  HoareTriple
    (Owner.claimAddress owner address oSkHandle)
    (fun _ => True)
    (fun _ _ => True)
:= by
  unfold Owner.claimAddress
  step
  step by simp_all only [PersistentLocalState.LocalStateInv.Invariant]; grind
  step by simp only [ProtocolEvent.EventInv.Invariant]
  step by simp_all only [PersistentLocalState.LocalStateInv.Invariant]; grind
  grind

@[instance]
theorem LetsEncrypt.initiate.proof (server: Participant) (address: String) (skHandle: Nat):
  HoareTriple
    (LetsEncrypt.initiate server address skHandle)
    (fun _ => True)
    (fun _ _ => True)
:= by
  unfold LetsEncrypt.initiate
  step with ⟨ (fun _ => Label.pub), Usage.nothing ⟩
  step
  step with ⟨ (fun _ => Label.secret), Usage.nothing ⟩
  step with ⟨ sigAcmeUsage ⟩ by simp_all [Signature.SignPred.Pred, LongTermKeys.IsLongTermSecretKey, sigAcmeUsage]; grind
  step
  step by simp_all only [PersistentLocalState.LocalStateInv.Invariant]; grind
  step
  grind

@[instance]
theorem Owner.respond.proof (owner server: Participant) (msgHandle lePkHandle stHandle: Nat):
  HoareTriple
    (Owner.respond owner server msgHandle lePkHandle stHandle)
    (fun _ => True)
    (fun _ _ => True)
:= by
  unfold Owner.respond
  step
  step
  step
  step with ⟨ sigAcmeUsage ⟩ by simp_all [LongTermKeys.IsLongTermPublicKey]; grind
  step
  step by simp_all only [PersistentLocalState.LocalStateInv.Invariant]; grind
  step with ⟨ (fun _ => Label.secret), Usage.nothing ⟩
  step with ⟨ sigAcmeUsage ⟩ by simp_all [PersistentLocalState.LocalStateInv.Invariant, Signature.SignPred.Pred]; grind
  step by simp_all [PersistentLocalState.LocalStateInv.Invariant, PersistentGlobalState.GlobalStateInv.Invariant, Signature.SignPred.Pred]; grind
  step
  step
  grind

local
instance (priority := high)
  [ExecTrace.Def] [ProofTrace.Def]
  [Bytes.Invariants.Def]
  (vkey msg sig: Bytes)
  : HoareTriplePureGhost
    (Signature.verify vkey msg sig)
    (skUsg: Usage)
    (fun _tr => True)
    (fun res _tr => res = Signature.verify vkey msg sig)
where
  pf := by grind

theorem signature_of_verify
  (vkey msg sig: Bytes)
  : Signature.verify vkey msg sig = true →
    ∃ sk nonce,
      vkey = Signature.vk sk ∧
      sig = Signature.sign sk nonce msg
:= by
  simp only [Signature.sign, Signature.verify, Signature.vk]
  grind

theorem sign_inj
  (sk1 sk2 nonce1 nonce2 msg1 msg2: Bytes)
  : Signature.sign sk1 nonce1 msg1 = Signature.sign sk2 nonce2 msg2  →
    sk1 = sk2
:= by
  simp only [Signature.sign]
  grind

@[instance]
theorem LetsEncrypt.finish.proof (server: Participant) (msgHandle pendingStHandle dnsEntryHandle: Nat):
  HoareTriple
    (LetsEncrypt.finish server msgHandle pendingStHandle dnsEntryHandle)
    (fun _ => True)
    (fun _ _ => True)
:= by
  unfold LetsEncrypt.finish
  step
  step
  step
  step
  step
  step with ⟨ sigAcmeUsage ⟩
  step by
    simp_all [PersistentGlobalState.GlobalStateInv.Invariant, ProtocolEvent.EventInv.Invariant]
    grind [signature_of_verify, sign_inj]
  step
  grind

@[instance]
theorem OwnerKeyState.compromise.proof (stHandle: Nat): HoareTriple (OwnerKeyState.compromise stHandle) (fun _ => True) (fun _ _ => True)
:= by unfold OwnerKeyState.compromise; step; grind

@[instance]
theorem OwnerAddressState.compromise.proof (stHandle: Nat): HoareTriple (OwnerAddressState.compromise stHandle) (fun _ => True) (fun _ _ => True)
:= by unfold OwnerAddressState.compromise; step; grind

@[instance]
theorem LetsEncryptPendingChallengeState.compromise.proof (stHandle: Nat): HoareTriple (LetsEncryptPendingChallengeState.compromise stHandle) (fun _ => True) (fun _ _ => True)
:= by unfold LetsEncryptPendingChallengeState.compromise; step; grind

@[instance]
theorem DnsEntry.compromise.proof (stHandle: Nat): HoareTriple (DnsEntry.compromise stHandle) (fun _ => True) (fun _ _ => True)
:= by unfold DnsEntry.compromise; step; grind

end Proofs

section ReachabilityImpliesInvariant

variable [HasTraceInvariant]

-- Future work: the following section is boilerplate that could be meta-programmed
section
public instance: Trace.invariant_of_reachable.Part Owner.generateKeyPair.transitionSystem := .mk (fun owner => Owner.generateKeyPair.proof owner)
public instance: Trace.invariant_of_reachable.Part Owner.claimAddress.transitionSystem := .mk (fun (owner, address, oSkHandle) => Owner.claimAddress.proof owner address oSkHandle)
public instance: Trace.invariant_of_reachable.Part LetsEncrypt.initiate.transitionSystem := .mk (fun (server, address, skHandle) => LetsEncrypt.initiate.proof server address skHandle)
public instance: Trace.invariant_of_reachable.Part Owner.respond.transitionSystem := .mk (fun (owner, server, msgHandle, lePkHandle, stHandle) => Owner.respond.proof owner server msgHandle lePkHandle stHandle)
public instance: Trace.invariant_of_reachable.Part LetsEncrypt.finish.transitionSystem := .mk (fun (server, msgHandle, pendingStHandle, dnsEntryHandle) => LetsEncrypt.finish.proof server msgHandle pendingStHandle dnsEntryHandle)
public instance: Trace.invariant_of_reachable.Part OwnerKeyState.compromise.transitionSystem := .mk (fun stHandle => OwnerKeyState.compromise.proof stHandle)
public instance: Trace.invariant_of_reachable.Part OwnerAddressState.compromise.transitionSystem := .mk (fun stHandle => OwnerAddressState.compromise.proof stHandle)
public instance: Trace.invariant_of_reachable.Part LetsEncryptPendingChallengeState.compromise.transitionSystem := .mk (fun stHandle => LetsEncryptPendingChallengeState.compromise.proof stHandle)
public instance: Trace.invariant_of_reachable.Part DnsEntry.compromise.transitionSystem := .mk (fun stHandle => DnsEntry.compromise.proof stHandle)
end

#combine into Trace.invariant_of_reachable from
  Network,
  Random,
  LongTermKeys "ACME PKI",
  Owner.generateKeyPair,
  Owner.claimAddress,
  LetsEncrypt.initiate,
  Owner.respond,
  LetsEncrypt.finish,
  OwnerKeyState.compromise,
  OwnerAddressState.compromise,
  LetsEncryptPendingChallengeState.compromise,
  DnsEntry.compromise,

end ReachabilityImpliesInvariant

end DY.Example.ACME.WithoutDEO
