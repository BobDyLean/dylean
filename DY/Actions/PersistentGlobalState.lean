module

public import DY.Trace
public import DY.Bytes
public import DY.Actions.Network -- for compromise
public import DY.Actions.ProtocolEvent -- for compromise
public import DY.Comparse -- for compromise
import DY.Meta.Step

namespace DY.PersistentGlobalState

section State

section Execution

namespace State

public
structure TracePart.Exec (StateT: Type) where
  st: StateT

public
def TracePart.baseAttackerKnows [Bytes.Def] [ExecTrace.Def] (StateT: Type): Trace.BaseAttackerKnows.Part (TracePart.Exec StateT) where
  AttackerKnows _ _ _ := False

end State

public
def storeGlobalState
  {StateT: Type}
  [ExecTrace.Def] [ExecTrace.Has (State.TracePart.Exec StateT)]
  (st: StateT)
  : Traceful Nat
:= do
  let entry: State.TracePart.Exec StateT := { st }
  appendEntry entry

public
def getGlobalState
  {StateT: Type}
  [ExecTrace.Def] [ExecTrace.Has (State.TracePart.Exec StateT)]
  (handle: Nat)
  : Traceful StateT
:= do
  let e: State.TracePart.Exec StateT ← getEntry handle
  return e.st

end Execution

section Proof

public
class GlobalStateInv [ExecTrace.Def] [ProofTrace.Def] (StateT: Type) where
  Invariant: StateT → ProofTrace → Prop
  invariant_mono: ∀ st tr1 tr2,
    tr1 ≤ tr2 →
    Invariant st tr1 →
    Invariant st tr2

grind_pattern GlobalStateInv.invariant_mono => tr1 ≤ tr2, GlobalStateInv.Invariant st tr1
grind_pattern [grind_mono] GlobalStateInv.invariant_mono => tr1 ≤ tr2, GlobalStateInv.Invariant st tr1

namespace State

public
abbrev TracePart.Proof (StateT: Type) := TracePart.Exec StateT

public
instance (StateT: Type): ProofTrace.Part (TracePart.Exec StateT) (TracePart.Proof StateT) := ProofTrace.Part.default (TracePart.Exec StateT)

public
instance (StateT: Type): ExecEntryAssociatedWithProofEntry (TracePart.Exec StateT) (TracePart.Proof StateT) where

public
instance TracePart.invariant
  [ExecTrace.Def] [ProofTrace.Def]
  (StateT: Type)
  [GlobalStateInv StateT]
  : Trace.Invariant.Part (TracePart.Proof StateT)
where
  Invariant tr entry :=
    GlobalStateInv.Invariant entry.st tr

public
instance
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def] [Bytes.Def] [Bytes.Invariants.Def]
  (StateT: Type)
  [ExecTrace.Has (TracePart.Exec StateT)]
  [ProofTrace.Has (TracePart.Proof StateT)]
  [GlobalStateInv StateT]
  [Trace.Invariant.Has (TracePart.Proof StateT)]
  : Trace.publishable_of_baseAttackerKnows.Part (TracePart.Proof StateT) (TracePart.baseAttackerKnows StateT)
where
  pf trBefore entry b := by
    simp [TracePart.baseAttackerKnows]

end State

@[instance]
public
theorem storeGlobalState.proof
  {StateT: Type}
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [GlobalStateInv StateT]
  [ExecTrace.Has (State.TracePart.Exec StateT)] [ProofTrace.Has (State.TracePart.Proof StateT)] [Trace.Invariant.Has (State.TracePart.Proof StateT)]
  (st: StateT)
  : HoareTriple
    (storeGlobalState st)
    (fun tr => GlobalStateInv.Invariant st tr)
    (fun _ _ => True)
:= by
  unfold storeGlobalState
  dsimp only
  step with ⟨ fun _ => State.TracePart.Exec.mk st ⟩ by simp_all [ProofTrace.Part.erase, Trace.Invariant.Part.Invariant]
  grind

@[instance]
public
theorem getGlobalState.proof
  {StateT: Type}
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [GlobalStateInv StateT]
  [ExecTrace.Has (State.TracePart.Exec StateT)] [ProofTrace.Has (State.TracePart.Proof StateT)] [Trace.Invariant.Has (State.TracePart.Proof StateT)]
  (handle: Nat)
  : HoareTriple
    (getGlobalState handle: Traceful StateT)
    (fun _ => True)
    (fun st tr => GlobalStateInv.Invariant st tr)
:= by
  unfold getGlobalState
  step
  have: GlobalStateInv.Invariant e.st tr := by simp_all [ProofTrace.Part.erase, Trace.Invariant.Part.Invariant]; grind
  rename_i h; clear h
  step
  grind

end Proof

end State

section Compromise

section Execution

namespace Compromise

public
structure CompromiseEvent (StateT: Type) where
  state: StateT

#combine (StateT: Type) into ExecTrace, Trace.BaseAttackerKnows from ProtocolEvent (CompromiseEvent StateT)

end Compromise

public
def compromise
  (StateT: Type)
  [Bytes.Def] [Bytes.length.Def]
  [Bytes.Has Literal.BytesPart.Functor] [Bytes.length.Has Literal.BytesPart.length]
  [Bytes.Has Concat.BytesPart.Functor] [Bytes.length.Has Concat.BytesPart.length]
  [Comparse.ParseableSerializable StateT]
  [ExecTrace.Def]
  [ExecTrace.Has Network.TracePart.Exec]
  [ExecTrace.Has (State.TracePart.Exec StateT)]
  [ExecTrace.Has (Compromise.TracePart.Exec StateT)]
  (handle: Nat)
  : Traceful Nat
:= do
  let state: StateT ← getGlobalState handle
  ProtocolEvent.logEvent ({ state }: Compromise.CompromiseEvent StateT)
  Network.sendMessage (Comparse.serialize state)

public
def GlobalStateCompromised
  {StateT: Type}
  [ExecTrace.Def] [ExecTrace.Has (Compromise.TracePart.Exec StateT)]
  (state: StateT)
  (tr: ExecTrace)
  : Prop
:=
  tr.EventLogged ({ state }: Compromise.CompromiseEvent StateT)

public
theorem GlobalStateCompromised.mono
  {StateT: Type}
  [ExecTrace.Def] [ExecTrace.Has (Compromise.TracePart.Exec StateT)]
  (state: StateT)
  (tr1 tr2: ExecTrace)
  : tr1 ≤ tr2 →
    GlobalStateCompromised state tr1 →
    GlobalStateCompromised state tr2
:= by
  simp [GlobalStateCompromised]
  grind

grind_pattern GlobalStateCompromised.mono => tr1 ≤ tr2, GlobalStateCompromised state tr1
grind_pattern [grind_mono] GlobalStateCompromised.mono => tr1 ≤ tr2, GlobalStateCompromised state tr1

end Execution

section Proof

namespace Compromise

public
instance
  {StateT: Type}
  [ExecTrace.Def] [ProofTrace.Def]
  : ProtocolEvent.EventInv (CompromiseEvent StateT)
where
  Invariant _ _ := True

#combine (StateT: Type) into
  ProofTrace,
  Trace.Invariant,
  Trace.publishable_of_baseAttackerKnows,
from
  ProtocolEvent (Compromise.CompromiseEvent StateT)

end Compromise

public
def label
  {StateT: Type}
  [ExecTrace.Def] [ExecTrace.Has (Compromise.TracePart.Exec StateT)]
  (state: StateT)
:=
  ProtocolEvent.label ({ state }: Compromise.CompromiseEvent StateT)

public
theorem isCorrupt_label
  {StateT: Type}
  [ExecTrace.Def] [ExecTrace.Has (Compromise.TracePart.Exec StateT)]
  (state: StateT)
  (tr: ExecTrace)
  : (label state).IsCorrupt tr = GlobalStateCompromised state tr
:= by
  grind [label, GlobalStateCompromised]

grind_pattern isCorrupt_label => (label state).IsCorrupt tr

public
class CompromisableGlobalStateInv
  (StateT: Type)
  [ExecTrace.Def] [ProofTrace.Def]
  [Bytes.Def] [Bytes.length.Def]
  [Bytes.Has Literal.BytesPart.Functor] [Bytes.length.Has Literal.BytesPart.length]
  [Bytes.Has Concat.BytesPart.Functor] [Bytes.length.Has Concat.BytesPart.length]
  [Bytes.Invariants.Def]
  [Comparse.ParseableSerializable StateT]
  [ExecTrace.Has (Compromise.TracePart.Exec StateT)]
extends
  GlobalStateInv StateT
where
  knowableBy_of_invariant:
    ∀ (state: StateT) tr,
      GlobalStateInv.Invariant state tr →
      Comparse.IsWellFormed (Bytes.KnowableBy (label state)) state tr

@[instance]
public
theorem compromise.proof
  {StateT: Type}
  [Bytes.Def] [Bytes.length.Def]
  [Bytes.Has Literal.BytesPart.Functor] [Bytes.length.Has Literal.BytesPart.length]
  [Bytes.Has Concat.BytesPart.Functor] [Bytes.length.Has Concat.BytesPart.length]
  [Comparse.ParseableSerializable StateT]
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [ExecTrace.Has Network.TracePart.Exec]
  [ProofTrace.Has Network.TracePart.Proof]
  [ExecTrace.Has (State.TracePart.Exec StateT)]
  [ProofTrace.Has (State.TracePart.Proof StateT)]
  [ExecTrace.Has (Compromise.TracePart.Exec StateT)]
  [ProofTrace.Has (Compromise.TracePart.Proof StateT)]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [Comparse.ParseableSerializable StateT]
  [CompromisableGlobalStateInv StateT]
  [Trace.Invariant.Has Network.TracePart.Proof]
  [Trace.Invariant.Has (State.TracePart.Proof StateT)]
  [Trace.Invariant.Has (Compromise.TracePart.Proof StateT)]
  (handle: Nat)
  : HoareTriple
    (compromise StateT handle)
    (fun _ => True)
    (fun _ _ => True)
:= by
  unfold compromise
  step
  step by simp [ProtocolEvent.EventInv.Invariant]
  step by
    have := CompromisableGlobalStateInv.knowableBy_of_invariant state tr
    have : (label state).IsCorrupt tr.erase := by simp_all [label, ProtocolEvent.isCorrupt_label]
    grind [Comparse.IsWellFormed, Label.canFlow_trans]
  grind

end Proof

end Compromise

section CompromisableState

namespace CompromisableState

#combine (StateT: Type) into ExecTrace, Trace.BaseAttackerKnows from
  State StateT,
  Compromise StateT

#combine (StateT: Type) into ProofTrace from
  State StateT,
  Compromise StateT,

#combine
  (StateT: Type)
  [Bytes.Def] [Bytes.Invariants.Def] [Bytes.length.Def]
  [Bytes.Has Literal.BytesPart.Functor] [Bytes.length.Has Literal.BytesPart.length]
  [Bytes.Has Concat.BytesPart.Functor] [Bytes.length.Has Concat.BytesPart.length]
  [Comparse.ParseableSerializable StateT]
  [ExecTrace.Has (TracePart.Exec StateT)]
  [CompromisableGlobalStateInv StateT]
into
  Trace.Invariant,
  Trace.publishable_of_baseAttackerKnows__noExecHas,
from
  State StateT,
  Compromise StateT,

end CompromisableState

end CompromisableState

end DY.PersistentGlobalState
