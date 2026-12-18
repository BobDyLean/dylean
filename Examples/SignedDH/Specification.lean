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

namespace DY.Example.SignedDH

open DY.Comparse

public section ExecBytesConfig

combine% def BytesParts := Random, Literal, Concat, Hash, Signature, DiffieHellman

combine% class HasExecBytes where
  Bytes, Bytes.length, Bytes.AttackerKnows from ...BytesParts

end ExecBytesConfig

public section Structures

variable [HasExecBytes]

structure ClientMessage where
  xPk: Bytes

structure ServerMessage where
  yPk: Bytes
  sig: Bytes

structure SigInput where
  xPk: Bytes
  yPk: Bytes

structure ClientInitiateState where
  xPk: Bytes
  xSk: Bytes

structure ClientFinishState where
  xPk: Bytes
  kC: Bytes

structure ServerFinishState where
  yPk: Bytes
  kS: Bytes

inductive SignedDhEvent where
  | clientInitiate (client: Participant) (xPk: Bytes)
  | serverFinish (server: Participant) (xPk: Bytes) (yPk: Bytes) (kS: Bytes)
  | clientFinish (client server: Participant) (xPk: Bytes) (yPk: Bytes) (kC: Bytes)
deriving DecidableEq

end Structures

-- Future work: the following section is boilerplate that could be meta-programmed
public section Formats

variable [HasExecBytes]

public
instance: ParseableSerializable ClientMessage := .mk <|
  .triviallyIsomorphic
    (.bytes)
    (fun xPk => { xPk })
    (fun { xPk := xPk } => xPk)

public
theorem ClientMessage.isWellFormed_eq
  (pre: Bytes → τ → Prop) [BytesCompatibleTracePred pre] (x: ClientMessage) (tr: τ):
  IsWellFormed pre x tr = pre x.xPk tr
:= by
  simp [Comparse.IsWellFormed, Comparse.ParseableSerializable.mf]

grind_pattern ClientMessage.isWellFormed_eq => IsWellFormed pre x tr
grind_pattern [grind_mono] ClientMessage.isWellFormed_eq => IsWellFormed pre x tr

public
instance: ParseableSerializable ServerMessage := .mk <|
  .triviallyIsomorphic
  (.prod .unboundedBytes .bytes)
  (fun ⟨ yPk, sig ⟩ => { yPk, sig })
  (fun { yPk, sig } => ⟨ yPk, sig ⟩)

public
theorem ServerMessage.isWellFormed_eq
  (pre: Bytes → τ → Prop) [BytesCompatibleTracePred pre] (x: ServerMessage) (tr: τ):
  IsWellFormed pre x tr = (
    pre x.yPk tr ∧
    pre x.sig tr
  )
:= by
  simp [Comparse.IsWellFormed, Comparse.ParseableSerializable.mf]

grind_pattern ServerMessage.isWellFormed_eq => IsWellFormed pre x tr
grind_pattern [grind_mono] ServerMessage.isWellFormed_eq => IsWellFormed pre x tr

public
instance: ParseableSerializable SigInput := .mk <|
  .triviallyIsomorphic
  (.prod .unboundedBytes .bytes)
  (fun ⟨ xPk, yPk ⟩ => { xPk, yPk })
  (fun { xPk, yPk } => ⟨ xPk, yPk ⟩)

public
theorem SigInput.isWellFormed_eq
  (pre: Bytes → τ → Prop) [BytesCompatibleTracePred pre] (x: SigInput) (tr: τ):
  IsWellFormed pre x tr = (
    pre x.xPk tr ∧
    pre x.yPk tr
  )
:= by
  simp [Comparse.IsWellFormed, Comparse.ParseableSerializable.mf]

grind_pattern SigInput.isWellFormed_eq => IsWellFormed pre x tr
grind_pattern [grind_mono] SigInput.isWellFormed_eq => IsWellFormed pre x tr

public
instance: ParseableSerializable ClientInitiateState := .mk <|
  .triviallyIsomorphic
    (.prod .unboundedBytes .bytes)
    (fun ⟨ xPk, xSk ⟩ => { xPk, xSk })
    (fun { xPk, xSk } => ⟨ xPk, xSk ⟩)

public
theorem ClientInitiateState.isWellFormed_eq
  (pre: Bytes → τ → Prop) [BytesCompatibleTracePred pre] (x: ClientInitiateState) (tr: τ):
  IsWellFormed pre x tr = (pre x.xPk tr ∧ pre x.xSk tr)
:= by
  simp [Comparse.IsWellFormed, Comparse.ParseableSerializable.mf]

grind_pattern ClientInitiateState.isWellFormed_eq => IsWellFormed pre x tr

public
instance: ParseableSerializable ClientFinishState := .mk <|
  .triviallyIsomorphic
    (.prod .unboundedBytes .bytes)
    (fun ⟨ xPk, kC ⟩ => { xPk, kC })
    (fun { xPk, kC } => ⟨ xPk, kC ⟩)

public
theorem ClientFinishState.isWellFormed_eq
  (pre: Bytes → τ → Prop) [BytesCompatibleTracePred pre] (x: ClientFinishState) (tr: τ):
  IsWellFormed pre x tr = (pre x.xPk tr ∧ pre x.kC tr)
:= by
  simp [Comparse.IsWellFormed, Comparse.ParseableSerializable.mf]

grind_pattern ClientFinishState.isWellFormed_eq => IsWellFormed pre x tr

public
instance: ParseableSerializable ServerFinishState := .mk <|
  .triviallyIsomorphic
  (.prod .unboundedBytes .bytes)
  (fun ⟨ yPk, kS ⟩ => { yPk, kS })
  (fun { yPk, kS } => ⟨ yPk, kS ⟩)

public
theorem ServerFinishState.isWellFormed_eq
  (pre: Bytes → τ → Prop) [BytesCompatibleTracePred pre] (x: ServerFinishState) (tr: τ):
  IsWellFormed pre x tr = (pre x.yPk tr ∧ pre x.kS tr)
:= by
  simp [Comparse.IsWellFormed, Comparse.ParseableSerializable.mf]

grind_pattern ServerFinishState.isWellFormed_eq => IsWellFormed pre x tr

end Formats

public section ExecTraceConfig

combine% def TraceParts :=
  Network,
  Random,
  ProtocolEvent SignedDH.SignedDhEvent,
  PersistentLocalState.CompromisableState SignedDH.ClientInitiateState,
  PersistentLocalState.CompromisableState SignedDH.ClientFinishState,
  PersistentLocalState.CompromisableState SignedDH.ServerFinishState,
  LongTermKeys "SignedDH PKI",

combine% class HasExecTrace extends HasExecBytes where
  ExecTrace, Trace.BaseAttackerKnows from ...TraceParts

end ExecTraceConfig

public section Specification

variable [HasExecTrace]

instance: LongTermKeys.ExecConfig "SignedDH PKI" Signature.vk where

def Client.initiate (me: Participant): Traceful (Nat × Nat) := do
  let xSk ← Random.genRand 32
  let xPk := DiffieHellman.dhPk xSk

  ProtocolEvent.logEvent (SignedDhEvent.clientInitiate me xPk)
  let stHandle ← PersistentLocalState.storeLocalState me ({ xPk, xSk }: ClientInitiateState)
  let msgHandle ← Network.sendMessage (serialize ({ xPk } : ClientMessage))
  return (stHandle, msgHandle)

def Server.receive (me: Participant) (skHandle: Nat) (msgHandle: Nat): Traceful (Nat × Nat) := do
  let msgBytes ← Network.receiveMessage msgHandle
  let msg: ClientMessage ← parse msgBytes
  let xPk := msg.xPk
  let serverSigKey ← LongTermKeys.getPrivateKey "SignedDH PKI" me skHandle

  let ySk ← Random.genRand 32
  let yPk := DiffieHellman.dhPk ySk
  let kS := Hash.hash (DiffieHellman.dh xPk ySk)
  let sigNonce ← Random.genRand 32
  let sig := Signature.sign serverSigKey sigNonce (serialize ({xPk, yPk}: SigInput))

  ProtocolEvent.logEvent (SignedDhEvent.serverFinish me xPk yPk kS)
  let stHandle ← PersistentLocalState.storeLocalState me ({ yPk, kS }: ServerFinishState)
  let msgHandle ← Network.sendMessage (serialize ({ yPk, sig } : ServerMessage))
  return (stHandle, msgHandle)

def Client.finish (me: Participant) (server: Participant) (pkHandle: Nat) (msgHandle: Nat) (stHandle: Nat) : Traceful Nat := do
  let msgBytes ← Network.receiveMessage msgHandle
  let msg: ServerMessage ← parse msgBytes

  let ({xPk, xSk}: ClientInitiateState) ← PersistentLocalState.getLocalState me stHandle
  let serverVk ← LongTermKeys.getPublicKey "SignedDH PKI" server pkHandle

  guard (Signature.verify serverVk (serialize ({ xPk, yPk := msg.yPk }: SigInput)) msg.sig)
  let kC := Hash.hash (DiffieHellman.dh msg.yPk xSk)

  ProtocolEvent.logEvent (SignedDhEvent.clientFinish me server xPk msg.yPk kC)
  let finalStHandle ← PersistentLocalState.storeLocalState me ({ xPk, kC }: ClientFinishState)
  return finalStHandle

def ClientInitiateState.compromise (stHandle: Nat): Traceful Nat := do
  PersistentLocalState.compromise ClientInitiateState stHandle

def ClientFinishState.compromise (stHandle: Nat): Traceful Nat := do
  PersistentLocalState.compromise ClientFinishState stHandle

def ServerFinishState.compromise (stHandle: Nat): Traceful Nat := do
  PersistentLocalState.compromise ServerFinishState stHandle

end Specification

public section SecurityPredicates

variable [HasExecTrace]

def ClientEphemeralStateCompromised
  (me: Participant) (xPk: Bytes)
  (tr: ExecTrace)
  : Prop
:=
  (∃ xSk, PersistentLocalState.LocalStateCompromised me ({xPk, xSk}: ClientInitiateState) tr) ∨
  (∃ kC, PersistentLocalState.LocalStateCompromised me ({xPk, kC}: ClientFinishState) tr)

theorem ClientEphemeralStateCompromised.mono
  (me: Participant) (xPk: Bytes)
  (tr1 tr2: ExecTrace)
  : tr1 ≤ tr2 →
    ClientEphemeralStateCompromised me xPk tr1 →
    ClientEphemeralStateCompromised me xPk tr2
:= by
  simp only [ClientEphemeralStateCompromised]
  grind

grind_pattern ClientEphemeralStateCompromised.mono => tr1 ≤ tr2, ClientEphemeralStateCompromised me xPk tr1

def ServerEphemeralStateCompromised
  (me: Participant) (yPk: Bytes)
  (tr: ExecTrace)
  : Prop
:=
  (∃ kS, PersistentLocalState.LocalStateCompromised me ({yPk, kS}: ServerFinishState) tr)

theorem ServerEphemeralStateCompromised.mono
  (me: Participant) (yPk: Bytes)
  (tr1 tr2: ExecTrace)
  : tr1 ≤ tr2 →
    ServerEphemeralStateCompromised me yPk tr1 →
    ServerEphemeralStateCompromised me yPk tr2
:= by
  simp only [ServerEphemeralStateCompromised]
  grind

grind_pattern ServerEphemeralStateCompromised.mono => tr1 ≤ tr2, ServerEphemeralStateCompromised me yPk tr1

end SecurityPredicates

public section Reachability

variable [HasExecTrace]

-- Future work: the following section is boilerplate that could be meta-programmed
@[expose] public section
def Client.initiate.transitionSystem: TransitionSystem := .make (fun me => Client.initiate me)
def Server.receive.transitionSystem: TransitionSystem := .make (fun (me, skHandle, msgHandle) => Server.receive me skHandle msgHandle)
def Client.finish.transitionSystem: TransitionSystem := .make (fun (me, server, pkHandle, msgHandle, stHandle) => Client.finish me server pkHandle msgHandle stHandle)
def ClientInitiateState.compromise.transitionSystem: TransitionSystem := .make (fun stHandle => ClientInitiateState.compromise stHandle)
def ServerFinishState.compromise.transitionSystem: TransitionSystem := .make (fun stHandle => ServerFinishState.compromise stHandle)
def ClientFinishState.compromise.transitionSystem: TransitionSystem := .make (fun stHandle => ClientFinishState.compromise stHandle)
end

combine% def transitions :=
  Network,
  Random,
  LongTermKeys "SignedDH PKI",
  Client.initiate,
  Server.receive,
  Client.finish,
  ClientInitiateState.compromise,
  ClientFinishState.compromise,
  ServerFinishState.compromise,

combine% part TransitionSystem from ...transitions

end Reachability

end DY.Example.SignedDH
