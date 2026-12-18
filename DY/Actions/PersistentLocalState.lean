module

public import DY.Trace
public import DY.Bytes
public import DY.Actions.PersistentGlobalState
import DY.Meta.Step

namespace DY

public
abbrev Participant := String

namespace PersistentLocalState

section State

section Execution

public
structure LocalState (StateT: Type) where
  participant: Participant
  state: StateT

public -- it is useful to implement attacker programs
instance
  [Bytes.Def] [Bytes.length.Def]
  [Bytes has% Literal] [Bytes.length has% Literal]
  [Bytes has% Concat] [Bytes.length has% Concat]
  (StateT: Type)
  [Comparse.ParseableSerializable StateT]
  : Comparse.ParseableSerializable (LocalState StateT)
:= .mk <|
  .triviallyIsomorphic
    (.prod .unboundedString Comparse.ParseableSerializable.mf)
    (fun ⟨ participant, state ⟩ => { participant, state })
    (fun { participant, state } => ⟨ participant, state ⟩)

public -- it is useful to implement attacker programs
theorem LocalState.isWellFormed_eq
  [Bytes.Def] [Bytes.length.Def]
  [Bytes has% Literal] [Bytes.length has% Literal]
  [Bytes has% Concat] [Bytes.length has% Concat]
  {StateT: Type} [Comparse.ParseableSerializable StateT]
  (pre: Bytes → τ → Prop) [Comparse.BytesCompatibleTracePred pre]
  (x: LocalState StateT) (tr: τ):
  Comparse.IsWellFormed pre x tr = Comparse.IsWellFormed pre x.state tr
:= by
  simp [Comparse.IsWellFormed, Comparse.ParseableSerializable.mf]

grind_pattern LocalState.isWellFormed_eq => Comparse.IsWellFormed pre x tr

namespace State

combine% part (StateT: Type) : ExecTrace, Trace.BaseAttackerKnows from
  PersistentGlobalState.State (LocalState StateT)

end State

public
def storeLocalState
  {StateT: Type}
  [ExecTrace.Def] [ExecTrace has% State StateT]
  (participant: Participant) (state: StateT)
  : Traceful Nat
:= do
  PersistentGlobalState.storeGlobalState ({ participant, state }: LocalState StateT)

public
def getLocalState
  {StateT: Type}
  [ExecTrace.Def] [ExecTrace has% State StateT]
  (participant: Participant) (handle: Nat)
  : Traceful StateT
:= do
  let st: LocalState StateT ← PersistentGlobalState.getGlobalState handle
  guard (st.participant = participant)
  return st.state

end Execution

section Proof

public
class LocalStateInv [ExecTrace.Def] [ProofTrace.Def] (StateT: Type) where
  Invariant: Participant → StateT → ProofTrace → Prop
  invariant_mono: ∀ p st tr1 tr2,
    tr1 ≤ tr2 →
    Invariant p st tr1 →
    Invariant p st tr2

grind_pattern LocalStateInv.invariant_mono => tr1 ≤ tr2, LocalStateInv.Invariant p st tr1
grind_pattern [grind_mono] LocalStateInv.invariant_mono => tr1 ≤ tr2, LocalStateInv.Invariant p st tr1

namespace State

public
instance
  [ExecTrace.Def] [ProofTrace.Def]
  (StateT: Type) [LocalStateInv StateT]
  : PersistentGlobalState.GlobalStateInv (LocalState StateT)
where
  Invariant st tr := LocalStateInv.Invariant st.participant st.state tr
  invariant_mono st tr1 tr2 := LocalStateInv.invariant_mono st.participant st.state tr1 tr2

combine% part (StateT: Type) :
  ProofTrace,
  Trace.Invariant [LocalStateInv StateT],
  Trace.publishable_of_baseAttackerKnows [LocalStateInv StateT]
    [ExecTrace has% State StateT] [ProofTrace has% State StateT] [Trace.Invariant has% State StateT]
from
  PersistentGlobalState.State (LocalState StateT)

end State

@[instance]
public
theorem storeLocalState.proof
  {StateT: Type}
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [LocalStateInv StateT]
  [ExecTrace has% State StateT] [ProofTrace has% State StateT] [Trace.Invariant has% State StateT]
  (participant: Participant) (state: StateT)
  : HoareTriple
    (storeLocalState participant state)
    (fun tr => LocalStateInv.Invariant participant state tr)
    (fun _ _ => True)
:= by
  unfold storeLocalState
  step by simp_all [PersistentGlobalState.GlobalStateInv.Invariant]
  grind

@[instance]
public
theorem getLocalState.proof
  {StateT: Type}
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [LocalStateInv StateT]
  [ExecTrace has% State StateT] [ProofTrace has% State StateT] [Trace.Invariant has% State StateT]
  (participant: Participant) (handle: Nat)
  : HoareTriple
    (getLocalState participant handle: Traceful StateT)
    (fun _ => True)
    (fun st tr => LocalStateInv.Invariant participant st tr)
:= by
  unfold getLocalState
  step
  step
  step
  simp_all [PersistentGlobalState.GlobalStateInv.Invariant]

end Proof

end State

section Compromise

section Execution

namespace Compromise

combine% part (StateT: Type) : ExecTrace, Trace.BaseAttackerKnows from
  PersistentGlobalState.Compromise (LocalState StateT),

end Compromise

public
def compromise
  (StateT: Type)
  [Bytes.Def] [Bytes.length.Def]
  [Bytes has% Literal] [Bytes.length has% Literal]
  [Bytes has% Concat] [Bytes.length has% Concat]
  [Comparse.ParseableSerializable StateT]
  [ExecTrace.Def]
  [ExecTrace has% Network]
  [ExecTrace has% State StateT]
  [ExecTrace has% Compromise StateT]
  (handle: Nat)
  : Traceful Nat
:= do
  PersistentGlobalState.compromise (LocalState StateT) handle

public
def LocalStateCompromised
  {StateT: Type}
  [ExecTrace.Def] [ExecTrace has% Compromise StateT]
  (participant: Participant) (state: StateT)
  (tr: ExecTrace)
  : Prop
:=
  PersistentGlobalState.GlobalStateCompromised ({ participant, state }: LocalState StateT) tr

public
theorem LocalStateCompromised.mono
  {StateT: Type}
  [ExecTrace.Def] [ExecTrace has% Compromise StateT]
  (participant: Participant) (state: StateT)
  (tr1 tr2: ExecTrace)
  : tr1 ≤ tr2 →
    LocalStateCompromised participant state tr1 →
    LocalStateCompromised participant state tr2
:= by
  simp [LocalStateCompromised]
  grind

grind_pattern LocalStateCompromised.mono => tr1 ≤ tr2, LocalStateCompromised participant state tr1
grind_pattern [grind_mono] LocalStateCompromised.mono => tr1 ≤ tr2, LocalStateCompromised participant state tr1

end Execution

section Proof

namespace Compromise

combine% part (StateT: Type) :
  ProofTrace,
  Trace.Invariant,
  Trace.publishable_of_baseAttackerKnows
    [ExecTrace has% Compromise StateT] [ProofTrace has% Compromise StateT] [Trace.Invariant has% Compromise StateT]
from
  PersistentGlobalState.Compromise (LocalState StateT)

end Compromise

public
def label
  {StateT: Type}
  [ExecTrace.Def] [ExecTrace has% Compromise StateT]
  (participant: Participant) (state: StateT)
:=
  PersistentGlobalState.label ({ participant, state }: LocalState StateT)

public
theorem isCorrupt_label
  {StateT: Type}
  [ExecTrace.Def] [ExecTrace has% Compromise StateT]
  (participant: Participant) (state: StateT)
  (tr: ExecTrace)
  : (label participant state).IsCorrupt tr = LocalStateCompromised participant state tr
:= by
  grind [label, LocalStateCompromised]

grind_pattern isCorrupt_label => (label participant state).IsCorrupt tr

public
class CompromisableLocalStateInv
  (StateT: Type)
  [ExecTrace.Def] [ProofTrace.Def]
  [Bytes.Def] [Bytes.Invariants.Def]
  [Bytes.length.Def]
  [Bytes has% Literal] [Bytes.length has% Literal]
  [Bytes has% Concat] [Bytes.length has% Concat]
  [Comparse.ParseableSerializable StateT]
  [ExecTrace has% Compromise StateT]
extends
  LocalStateInv StateT
where
  knowableBy_of_invariant:
    ∀ (participant: Participant) (state: StateT) tr,
      LocalStateInv.Invariant participant state tr →
      Comparse.IsWellFormed (Bytes.KnowableBy (label participant state)) state tr

instance
  [ExecTrace.Def] [ProofTrace.Def] [Bytes.Def] [Bytes.Invariants.Def]
  [Bytes.length.Def]
  [Bytes has% Literal] [Bytes.length has% Literal] [Bytes.Invariants has% Literal]
  [Bytes has% Concat] [Bytes.length has% Concat] [Bytes.Invariants has% Concat]
  (StateT: Type)
  [Comparse.ParseableSerializable StateT]
  [ExecTrace has% Compromise StateT]
  [CompromisableLocalStateInv StateT]
  : PersistentGlobalState.CompromisableGlobalStateInv (LocalState StateT)
where
  knowableBy_of_invariant := by
    intro { participant, state } tr
    have := CompromisableLocalStateInv.knowableBy_of_invariant participant state tr
    simp [label] at this
    simp [PersistentGlobalState.GlobalStateInv.Invariant]
    grind

@[instance]
public
theorem compromise.proof
  {StateT: Type}
  [Bytes.Def] [Bytes.length.Def]
  [Bytes has% Literal] [Bytes.length has% Literal]
  [Bytes has% Concat] [Bytes.length has% Concat]
  [Comparse.ParseableSerializable StateT]
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [ExecTrace has% Network]
  [ProofTrace has% Network]
  [ExecTrace has% State StateT]
  [ProofTrace has% State StateT]
  [ExecTrace has% Compromise StateT]
  [ProofTrace has% Compromise StateT]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [Bytes.Invariants has% Literal]
  [Bytes.Invariants has% Concat]
  [Comparse.ParseableSerializable StateT]
  [CompromisableLocalStateInv StateT]
  [Trace.Invariant has% Network]
  [Trace.Invariant has% State StateT]
  [Trace.Invariant has% Compromise StateT]
  (handle: Nat)
  : HoareTriple
    (compromise StateT handle)
    (fun _ => True)
    (fun _ _ => True)
:= by
  unfold compromise
  step
  grind

end Proof

end Compromise

section CompromisableState

namespace CompromisableState

combine% part (StateT: Type) : ExecTrace, Trace.BaseAttackerKnows from
  State StateT,
  Compromise StateT,

combine% part (StateT: Type) : ProofTrace
from
  State StateT,
  Compromise StateT,

combine% part
  (StateT: Type)
  [Bytes.Def] [Bytes.Invariants.Def]
  [Bytes.length.Def] [Bytes has% Literal] [Bytes.length has% Literal] [Bytes has% Concat] [Bytes.length has% Concat]
  [Comparse.ParseableSerializable StateT] [ExecTrace has% CompromisableState StateT]
  [CompromisableLocalStateInv StateT]
  :
  Trace.Invariant,
  Trace.publishable_of_baseAttackerKnows
    [ProofTrace has% CompromisableState StateT] [Trace.Invariant has% CompromisableState StateT]
from
  State StateT,
  Compromise StateT,

end CompromisableState

end CompromisableState

end DY.PersistentLocalState
