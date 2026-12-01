module

public import DY.Trace
public import DY.Bytes
public import DY.EquationalTheory.Literal
public import DY.EquationalTheory.Concat
public import DY.EquationalTheory.Hash
public import DY.EquationalTheory.Sign
public import DY.EquationalTheory.DiffieHellman
public import DY.Actions.Network
public import DY.Actions.Random
public import DY.Actions.ProtocolEvent
public import DY.Actions.PersistentLocalState
public import DY.Actions.LongTermKeys
public import DY.Comparse

namespace DY.Example.ACME

open DY.Comparse

-- Future work: the following section is boilerplate that could be meta-programmed
public section ExecBytesConfig

class HasExecBytes where
  [bytesFunc: Bytes.Def]
  [bytesFunc0: Bytes.Has Random.BytesPart.Functor]
  [bytesFunc1: Bytes.Has Literal.BytesPart.Functor]
  [bytesFunc2: Bytes.Has Concat.BytesPart.Functor]
  [canSign: Signature.CanSign Bytes]
  [bytesLen: Bytes.length.Def]
  [bytesLen0: Bytes.length.Has Random.BytesPart.length]
  [bytesLen1: Bytes.length.Has Literal.BytesPart.length]
  [bytesLen2: Bytes.length.Has Concat.BytesPart.length]
  [att: Bytes.AttackerKnows.Def]
  [att0: Bytes.AttackerKnows.Has Random.attackerKnows]
  [att1: Bytes.AttackerKnows.Has Literal.attackerKnows]
  [att2: Bytes.AttackerKnows.Has Concat.attackerKnows]

attribute [reducible, scoped instance] HasExecBytes.bytesFunc
attribute [reducible, scoped instance] HasExecBytes.bytesFunc0
attribute [reducible, scoped instance] HasExecBytes.bytesFunc1
attribute [reducible, scoped instance] HasExecBytes.bytesFunc2
attribute [reducible, scoped instance] HasExecBytes.canSign
attribute [reducible, scoped instance] HasExecBytes.bytesLen
attribute [           scoped instance] HasExecBytes.bytesLen0
attribute [           scoped instance] HasExecBytes.bytesLen1
attribute [           scoped instance] HasExecBytes.bytesLen2
attribute [reducible, scoped instance] HasExecBytes.att
attribute [           scoped instance] HasExecBytes.att0
attribute [           scoped instance] HasExecBytes.att1
attribute [           scoped instance] HasExecBytes.att2

end ExecBytesConfig

public section Structures

variable [HasExecBytes]

structure LetsEncryptMessage where
  token: Bytes
  sig: Bytes

structure OwnerMessage where
  address: String
  oPk: Bytes

structure OwnerKeyState where
  oSk: Bytes

structure OwnerAddressState where
  address: String
  oSk: Bytes

structure LetsEncryptPendingChallengeState where
  address: String
  token: Bytes

structure DnsEntry where
  address: String
  sig: Bytes

inductive AcmeEvent where
  | ownerRegisterAddress (address: String) (oPk: Bytes)
  | letsEncryptAcceptAddress (address: String) (oPk: Bytes)
deriving DecidableEq

end Structures

-- Future work: the following section is boilerplate that could be meta-programmed
public section Formats

variable [HasExecBytes]

public
instance: ParseableSerializable LetsEncryptMessage := .mk <|
  .triviallyIsomorphic
  (.prod .unboundedBytes .bytes)
  (fun ⟨ token, sig ⟩ => { token, sig })
  (fun { token, sig } => ⟨ token, sig ⟩)

public
theorem LetsEncryptMessage.isWellFormed_eq
  (pre: Bytes → τ → Prop) [BytesCompatibleTracePred pre] (x: LetsEncryptMessage) (tr: τ):
  IsWellFormed pre x tr = (
    pre x.token tr ∧
    pre x.sig tr
  )
:= by
  simp [Comparse.IsWellFormed, Comparse.ParseableSerializable.mf]

grind_pattern LetsEncryptMessage.isWellFormed_eq => IsWellFormed pre x tr
grind_pattern [grind_mono] LetsEncryptMessage.isWellFormed_eq => IsWellFormed pre x tr

public
instance: ParseableSerializable OwnerMessage := .mk <|
  .triviallyIsomorphic
  (.prod .unboundedString .bytes)
  (fun ⟨ address, oPk ⟩ => { address, oPk })
  (fun { address, oPk } => ⟨ address, oPk ⟩)

public
theorem OwnerMessage.isWellFormed_eq
  (pre: Bytes → τ → Prop) [BytesCompatibleTracePred pre] (x: OwnerMessage) (tr: τ):
  IsWellFormed pre x tr = (
    pre x.oPk tr
  )
:= by
  simp [Comparse.IsWellFormed, Comparse.ParseableSerializable.mf]

grind_pattern OwnerMessage.isWellFormed_eq => IsWellFormed pre x tr
grind_pattern [grind_mono] OwnerMessage.isWellFormed_eq => IsWellFormed pre x tr

public
instance: ParseableSerializable OwnerKeyState := .mk <|
  .triviallyIsomorphic
  (.bytes)
  (fun oSk => { oSk := oSk })
  (fun { oSk := oSk } => oSk)

public
theorem OwnerKeyState.isWellFormed_eq
  (pre: Bytes → τ → Prop) [BytesCompatibleTracePred pre] (x: OwnerKeyState) (tr: τ):
  IsWellFormed pre x tr = (
    pre x.oSk tr
  )
:= by
  simp [Comparse.IsWellFormed, Comparse.ParseableSerializable.mf]

grind_pattern OwnerKeyState.isWellFormed_eq => IsWellFormed pre x tr
grind_pattern [grind_mono] OwnerKeyState.isWellFormed_eq => IsWellFormed pre x tr

public
instance: ParseableSerializableNonExtensible OwnerAddressState := .mk <|
  .triviallyIsomorphic
  (.prod .unboundedString .unboundedBytes)
  (fun ⟨ address, oSk ⟩ => { address, oSk })
  (fun { address, oSk } => ⟨ address, oSk ⟩)

public
theorem OwnerAddressState.isWellFormed_eq
  (pre: Bytes → τ → Prop) [BytesCompatibleTracePred pre] (x: OwnerAddressState) (tr: τ):
  IsWellFormed pre x tr = (
    pre x.oSk tr
  )
:= by
  simp [Comparse.IsWellFormed, Comparse.ParseableSerializableNonExtensible.mf, Comparse.ParseableSerializable.mf]

grind_pattern OwnerAddressState.isWellFormed_eq => IsWellFormed pre x tr
grind_pattern [grind_mono] OwnerAddressState.isWellFormed_eq => IsWellFormed pre x tr

public
instance: ParseableSerializableNonExtensible LetsEncryptPendingChallengeState := .mk <|
  .triviallyIsomorphic
  (.prod .unboundedString .unboundedBytes)
  (fun ⟨ address, token ⟩ => { address, token })
  (fun { address, token } => ⟨ address, token ⟩)

public
theorem LetsEncryptPendingChallengeState.isWellFormed_eq
  (pre: Bytes → τ → Prop) [BytesCompatibleTracePred pre] (x: LetsEncryptPendingChallengeState) (tr: τ):
  IsWellFormed pre x tr = (
    pre x.token tr
  )
:= by
  simp [Comparse.IsWellFormed, Comparse.ParseableSerializableNonExtensible.mf, Comparse.ParseableSerializable.mf]

grind_pattern LetsEncryptPendingChallengeState.isWellFormed_eq => IsWellFormed pre x tr
grind_pattern [grind_mono] LetsEncryptPendingChallengeState.isWellFormed_eq => IsWellFormed pre x tr

public
instance: ParseableSerializable DnsEntry := .mk <|
  .triviallyIsomorphic
  (.prod .unboundedString .bytes)
  (fun ⟨ address, sig ⟩ => { address, sig })
  (fun { address, sig } => ⟨ address, sig ⟩)

public
theorem DnsEntry.isWellFormed_eq
  (pre: Bytes → τ → Prop) [BytesCompatibleTracePred pre] (x: DnsEntry) (tr: τ):
  IsWellFormed pre x tr = (
    pre x.sig tr
  )
:= by
  simp [Comparse.IsWellFormed, Comparse.ParseableSerializable.mf]

grind_pattern DnsEntry.isWellFormed_eq => IsWellFormed pre x tr
grind_pattern [grind_mono] DnsEntry.isWellFormed_eq => IsWellFormed pre x tr

end Formats

-- Future work: the following section is boilerplate that could be meta-programmed
public section ExecTraceConfig

class HasExecTrace extends HasExecBytes where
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

attribute [reducible, scoped instance] HasExecTrace.traceExec
attribute [reducible, scoped instance] HasExecTrace.traceExec0
attribute [reducible, scoped instance] HasExecTrace.traceExec1
attribute [reducible, scoped instance] HasExecTrace.traceExec2
attribute [reducible, scoped instance] HasExecTrace.traceExec3
attribute [reducible, scoped instance] HasExecTrace.traceExec4
attribute [reducible, scoped instance] HasExecTrace.traceExec5
attribute [reducible, scoped instance] HasExecTrace.traceExec6
attribute [reducible, scoped instance] HasExecTrace.traceExec7
attribute [reducible, scoped instance] HasExecTrace.attBase

end ExecTraceConfig

public section Specification

variable [HasExecTrace]

instance: LongTermKeys.ExecConfig "ACME PKI" Signature.vk where

def Owner.generateKeyPair (owner: Participant): Traceful (Nat × Nat) := do
  let oSk ← Random.genRand 32
  let oPk := Signature.vk oSk

  let msgHandle ← Network.sendMessage oPk
  let stHandle ← PersistentLocalState.storeLocalState owner ({ oSk }: OwnerKeyState)
  return (msgHandle, stHandle)

def Owner.claimAddress (owner: Participant) (address: String) (oSkHandle: Nat): Traceful Nat := do
  let st: OwnerKeyState ← PersistentLocalState.getLocalState owner oSkHandle
  let oPk := Signature.vk st.oSk
  ProtocolEvent.logEvent (AcmeEvent.ownerRegisterAddress address oPk)
  let stHandle ← PersistentLocalState.storeLocalState owner ({ address, oSk := st.oSk }: OwnerAddressState)
  return stHandle

def LetsEncrypt.initiate (server: Participant) (address: String) (skHandle: Nat): Traceful (Nat × Nat) := do
  let token ← Random.genRand 32

  let leSk ← LongTermKeys.getPrivateKey "ACME PKI" server skHandle
  let sigNonce ← Random.genRand 32
  let sig := Signature.sign leSk sigNonce token

  let msgHandle ← Network.sendMessage (serialize ({ token, sig } : LetsEncryptMessage))
  let pendingStHandle ← PersistentLocalState.storeLocalState server ({address, token}: LetsEncryptPendingChallengeState)
  return (msgHandle, pendingStHandle)

def Owner.respond (owner server: Participant) (msgHandle lePkHandle stHandle: Nat): Traceful (Nat × Nat) := do
  let lePk ← LongTermKeys.getPublicKey "ACME PKI" server lePkHandle
  let msgBytes ← Network.receiveMessage msgHandle
  let msg: LetsEncryptMessage ← parse msgBytes
  guard (Signature.verify lePk msg.token msg.sig)

  let st: OwnerAddressState ← PersistentLocalState.getLocalState owner stHandle
  let oPk := Signature.vk st.oSk
  let sigNonce ← Random.genRand 32
  let sig := Signature.sign st.oSk sigNonce msg.token

  let dnsEntryHandle ← PersistentGlobalState.storeGlobalState ({ address := st.address, sig }: DnsEntry)
  let msgHandle ← Network.sendMessage (serialize ({address := st.address, oPk}: OwnerMessage))
  return (dnsEntryHandle, msgHandle)

def LetsEncrypt.finish (server: Participant) (msgHandle pendingStHandle dnsEntryHandle: Nat): Traceful Unit := do
  let msgBytes ← Network.receiveMessage msgHandle
  let msg: OwnerMessage ← parse msgBytes

  let pendingSt: LetsEncryptPendingChallengeState ← PersistentLocalState.getLocalState server pendingStHandle
  let dnsEntry: DnsEntry ← PersistentGlobalState.getGlobalState dnsEntryHandle

  guard (pendingSt.address = dnsEntry.address)
  guard (Signature.verify msg.oPk pendingSt.token dnsEntry.sig)
  ProtocolEvent.logEvent (AcmeEvent.letsEncryptAcceptAddress dnsEntry.address msg.oPk)
  return ()

def OwnerKeyState.compromise (stHandle: Nat): Traceful Nat := do
  PersistentLocalState.compromise OwnerKeyState stHandle

def OwnerAddressState.compromise (stHandle: Nat): Traceful Nat := do
  PersistentLocalState.compromise OwnerAddressState stHandle

def LetsEncryptPendingChallengeState.compromise (stHandle: Nat): Traceful Nat := do
  PersistentLocalState.compromise LetsEncryptPendingChallengeState stHandle

def DnsEntry.compromise (stHandle: Nat): Traceful Nat := do
  PersistentGlobalState.compromise DnsEntry stHandle

end Specification

public section Reachability

variable [HasExecTrace]

-- Future work: the following section is boilerplate that could be meta-programmed
@[expose] public section
def Owner.generateKeyPair.transitionSystem: TransitionSystem := .make (fun owner => Owner.generateKeyPair owner)
def Owner.claimAddress.transitionSystem: TransitionSystem := .make (fun (owner, address, oSkHandle) => Owner.claimAddress owner address oSkHandle)
def LetsEncrypt.initiate.transitionSystem: TransitionSystem := .make (fun (server, address, skHandle) => LetsEncrypt.initiate server address skHandle)
def Owner.respond.transitionSystem: TransitionSystem := .make (fun (owner, server, msgHandle, lePkHandle, stHandle) => Owner.respond owner server msgHandle lePkHandle stHandle)
def LetsEncrypt.finish.transitionSystem: TransitionSystem := .make (fun (server, msgHandle, pendingStHandle, dnsEntryHandle) => LetsEncrypt.finish server msgHandle pendingStHandle dnsEntryHandle)

def OwnerKeyState.compromise.transitionSystem: TransitionSystem := .make (fun stHandle => OwnerKeyState.compromise stHandle)
def OwnerAddressState.compromise.transitionSystem: TransitionSystem := .make (fun stHandle => OwnerAddressState.compromise stHandle)
def LetsEncryptPendingChallengeState.compromise.transitionSystem: TransitionSystem := .make (fun stHandle => LetsEncryptPendingChallengeState.compromise stHandle)
def DnsEntry.compromise.transitionSystem: TransitionSystem := .make (fun stHandle => DnsEntry.compromise stHandle)
end

#combine into TransitionSystem from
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

end Reachability

end DY.Example.ACME
