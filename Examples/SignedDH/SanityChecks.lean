module

import DY.Meta
import DY.Meta.Utils
import Examples.SignedDH.Specification
import Examples.SignedDH.Instance
public meta import Examples.SignedDH.Instance

namespace DY.Example.SignedDH

-- TODO: move, but where?
theorem liftM_parse.preservesReachability
  {a: Type} [Comparse.ParseableSerializable a]
  (config: TransitionSystem)
  (buf: Bytes)
  : (liftM (Comparse.parse buf): Traceful a).PreservesReachability config (fun _ => True) (fun res _ => Comparse.FormatRel buf res)
:= by
  simp only [Traceful.PreservesReachability, Traceful.PreservesReachabilityFrom, liftM, monadLift, MonadLift.monadLift, Traceful.run_mk]
  grind

public
def honestAttacker: Traceful Unit := do
  let (_, pkHandle, skHandle) ← LongTermKeys.generateKeyPair "SignedDH PKI" "Bob" -- 4
  let (stClientHandle, msgClientHandle) ← Client.initiate "Alice" -- 4
  let (_stServerHandle, msgServerHandle) ← Server.receive "Bob" skHandle msgClientHandle -- 5
  let _ ← Client.finish "Alice" "Bob" pkHandle msgServerHandle stClientHandle -- 2

#guard (honestAttacker.run Trace.empty).fst = some ()

-- Future work: we could design a step-like tactic to automate this proof
theorem honestAttacker.preservesReachability
  : honestAttacker.PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold Traceful.PreservesReachability
  intro tr h_tr h_pre
  unfold honestAttacker

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (LongTermKeys.generateKeyPair.transitionSystem "SignedDH PKI")
  · assumption
  · simp [LongTermKeys.generateKeyPair.transitionSystem]
  intro ⟨ _, tsPk, tsSk ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Client.initiate.transitionSystem)
  · assumption
  · simp [Client.initiate.transitionSystem]
  intro ⟨ tsClientSt, tsMsgClient ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Server.receive.transitionSystem) _ ("Bob", tsSk, tsMsgClient)
  · assumption
  · simp [Server.receive.transitionSystem]
  intro ⟨ _, tsMsgServer ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Client.finish.transitionSystem) _ ("Alice", "Bob", tsPk, tsMsgServer, tsClientSt)
  · assumption
  · simp [Client.finish.transitionSystem]
  intro _ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.pure
  · assumption
  grind

set_option trustEvalAsAxioms true in
public
theorem honestAttacker.properties:
  let tr := (honestAttacker.run (Trace.empty)).snd.val
  tr.Reachable transitionSystem ∧
  ∃ t1 t2 xPk yPk k,
    t1 < t2 ∧
    tr.EventLoggedAt (SignedDhEvent.serverFinish "Bob" xPk yPk k) t1 ∧
    tr.EventLoggedAt (SignedDhEvent.clientFinish "Alice" "Bob" xPk yPk k) t2
:= by
  intro tr
  refine ⟨ ?_, ?_ ⟩
  · apply Traceful.reachable_of_preservesReachability honestAttacker.preservesReachability
    grind
  simp only [DY.Trace.eventLoggedAt_iff_eventAt?_eq_some]
  let witness :=
    match (Trace.eventAt? SignedDhEvent 10 tr) with
    | some (SignedDhEvent.serverFinish _ xPk yPk k) => (xPk, yPk, k)
    | _ => (Comparse.BytesLike.empty, Comparse.BytesLike.empty, Comparse.BytesLike.empty)
  refine ⟨ 10, 13, witness.fst, witness.snd.fst, witness.snd.snd, ?_ ⟩
  native_decide

/--
info: 'DY.Example.SignedDH.honestAttacker.properties' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 honestAttacker.properties._native.native_decide.ax_1_6]
-/
#guard_msgs in
#print axioms honestAttacker.properties

public
def compromiseClientEphAttacker: Traceful Unit := do
  honestAttacker
  let stClientHandle := 6
  let msgServerHandle := 12

  let compromiseHandle ← ClientInitiateState.compromise stClientHandle
  let globalStClientBytes ← Network.receiveMessage compromiseHandle
  let globalStClient: PersistentLocalState.LocalState ClientInitiateState ← Comparse.parse globalStClientBytes
  let stClient: ClientInitiateState := globalStClient.state

  let msgServerBytes ← Network.receiveMessage msgServerHandle
  let msgServer: ServerMessage ← Comparse.parse msgServerBytes

  let k := Hash.hash (DiffieHellman.dh msgServer.yPk stClient.xSk)
  let _ ← Network.sendMessage k
  return ()

#guard (compromiseClientEphAttacker.run Trace.empty).fst = some ()

-- Future work: we could design a step-like tactic to automate this proof
theorem compromiseClientEphAttacker.preservesReachability
  : compromiseClientEphAttacker.PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold Traceful.PreservesReachability
  intro tr h_tr h_pre
  unfold compromiseClientEphAttacker

  apply Traceful.PreservesReachabilityFrom.bind
  · apply honestAttacker.preservesReachability
  · assumption
  · grind
  intro _ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (ClientInitiateState.compromise.transitionSystem)
  · assumption
  · simp [ClientInitiateState.compromise.transitionSystem]
  intro compromiseHandle tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply Network.receiveMessage.preservesReachability
  · assumption
  · grind
  intro globalStClientBytes tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply liftM_parse.preservesReachability
  · assumption
  · grind
  intro globalStClient tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply Network.receiveMessage.preservesReachability
  · assumption
  · grind
  intro msgServerBytes tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply liftM_parse.preservesReachability
  · assumption
  · grind
  intro msgServer tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Network.transitionSystem)
  · assumption
  · apply Hash.attackerKnows_hash
    apply DiffieHellman.attackerKnows_dh
    · grind
    · grind
  intro _ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.pure
  · assumption
  grind

set_option trustEvalAsAxioms true in
public
theorem compromiseClientEphAttacker.properties:
  let tr := (compromiseClientEphAttacker.run (Trace.empty)).snd.val
  tr.Reachable transitionSystem ∧
  ∃ t1 xPk yPk k,
    tr.EventLoggedAt (SignedDhEvent.clientFinish "Alice" "Bob" xPk yPk k) t1 ∧
    k.AttackerKnows tr
:= by
  intro tr
  refine ⟨ ?_, ?_ ⟩
  · apply Traceful.reachable_of_preservesReachability compromiseClientEphAttacker.preservesReachability
    grind
  suffices
      ∃ t1 t2 xPk yPk k,
        tr.EventLoggedAt (SignedDhEvent.clientFinish "Alice" "Bob" xPk yPk k) t1 ∧
        tr.MessageSentAt k t2
  by
    have := Trace.attackerKnows_of_messageSentAt
    grind
  simp only [DY.Trace.eventLoggedAt_iff_eventAt?_eq_some]
  simp only [DY.Trace.messageSentAt_iff_messageSentAt?_eq_some]
  let witness :=
    match (Trace.eventAt? SignedDhEvent 13 tr) with
    | some (SignedDhEvent.clientFinish _ _ xPk yPk k) => (xPk, yPk, k)
    | _ => (Comparse.BytesLike.empty, Comparse.BytesLike.empty, Comparse.BytesLike.empty)
  refine ⟨ 13, 17, witness.fst, witness.snd.fst, witness.snd.snd, ?_ ⟩
  native_decide

/--
info: 'DY.Example.SignedDH.compromiseClientEphAttacker.properties' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compromiseClientEphAttacker.properties._native.native_decide.ax_1_7]
-/
#guard_msgs in
#print axioms compromiseClientEphAttacker.properties

public
def compromiseSigKeyAttacker: Traceful Unit := do
  let (_, pkHandle, skHandle) ← LongTermKeys.generateKeyPair "SignedDH PKI" "Bob" -- 4
  let compromiseHandle ← LongTermKeys.compromisePrivateKey "SignedDH PKI" skHandle -- 2
  let globalStSigkeyBytes ← Network.receiveMessage compromiseHandle
  let globalStSigkey: PersistentLocalState.LocalState (LongTermKeys.SecretKeyState "SignedDH PKI") ← Comparse.parse globalStSigkeyBytes
  let sigKey := globalStSigkey.state.sk

  let (stClientHandle, msgClientHandle) ← Client.initiate "Alice" -- 4

  let msgClientBytes ← Network.receiveMessage msgClientHandle
  let msgClient: ClientMessage ← Comparse.parse msgClientBytes
  let xPk := msgClient.xPk

  let ySk ← Random.attackerGenRand 32
  let yPk := DiffieHellman.dhPk ySk
  let k := Hash.hash (DiffieHellman.dh xPk ySk)
  let sigNonce ← Random.attackerGenRand 32
  let sig := Signature.sign sigKey sigNonce (Comparse.serialize ({xPk, yPk}: SigInput))
  let msgServerHandle ← Network.sendMessage (Comparse.serialize ({ yPk, sig } : ServerMessage)) -- 1
  let _ ← Client.finish "Alice" "Bob" pkHandle msgServerHandle stClientHandle -- 2
  let _ ← Network.sendMessage k -- 1
  return ()

#guard (compromiseSigKeyAttacker.run Trace.empty).fst = some ()

-- Future work: we could design a step-like tactic to automate this proof
theorem compromiseSigKeyAttacker.preservesReachability
  : compromiseSigKeyAttacker.PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold Traceful.PreservesReachability
  intro tr h_tr h_pre
  unfold compromiseSigKeyAttacker

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (LongTermKeys.generateKeyPair.transitionSystem "SignedDH PKI")
  · assumption
  · simp [LongTermKeys.generateKeyPair.transitionSystem]
  intro ⟨ _, pkHandle, skHandle ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (LongTermKeys.compromisePrivateKey.transitionSystem "SignedDH PKI")
  · assumption
  · simp [LongTermKeys.compromisePrivateKey.transitionSystem]
  intro compromiseHandle tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply Network.receiveMessage.preservesReachability
  · assumption
  · grind
  intro globalStSigkeyBytes tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply liftM_parse.preservesReachability
  · assumption
  · grind
  intro globalStSigkey tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Client.initiate.transitionSystem)
  · assumption
  · simp [Client.initiate.transitionSystem]
  intro ⟨ stClientHandle, msgClientHandle ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply Network.receiveMessage.preservesReachability
  · assumption
  · grind
  intro msgClientBytes tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply liftM_parse.preservesReachability
  · assumption
  · grind
  intro msgClient tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply Random.attackerGenRand.preservesReachability
  · grind
  · grind
  intro ySk tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply Random.attackerGenRand.preservesReachability
  · grind
  · grind
  intro sigNonce tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Network.transitionSystem)
  · assumption
  · simp only [Comparse.attackerKnows_serialize, ServerMessage.isWellFormed_eq]
    apply And.intro
    · apply DiffieHellman.attackerKnows_dhPk
      grind
    apply Signature.attackerKnows_sign
    · grind (ematch := 10) (gen := 10)
    · grind
    · simp only [Comparse.attackerKnows_serialize, SigInput.isWellFormed_eq]
      apply And.intro
      · grind
      · apply DiffieHellman.attackerKnows_dhPk
        grind
  intro msgServerHandle tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Client.finish.transitionSystem) _ ("Alice", "Bob", pkHandle, msgServerHandle, stClientHandle)
  · assumption
  · simp [Client.finish.transitionSystem]
  intro _ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Network.transitionSystem)
  · assumption
  · apply Hash.attackerKnows_hash
    apply DiffieHellman.attackerKnows_dh
    · grind (ematch := 10)
    · grind
  intro _ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.pure
  · assumption
  grind

set_option trustEvalAsAxioms true in
public
theorem compromiseSigKeyAttacker.properties:
  let tr := (compromiseSigKeyAttacker.run (Trace.empty)).snd.val
  tr.Reachable transitionSystem ∧
  ∃ t1 xPk yPk k,
    tr.EventLoggedAt (SignedDhEvent.clientFinish "Alice" "Bob" xPk yPk k) t1 ∧
    k.AttackerKnows tr
:= by
  intro tr
  refine ⟨ ?_, ?_ ⟩
  · apply Traceful.reachable_of_preservesReachability compromiseSigKeyAttacker.preservesReachability
    grind
  suffices
    ∃ t1 t2 xPk yPk k,
      tr.EventLoggedAt (SignedDhEvent.clientFinish "Alice" "Bob" xPk yPk k) t1 ∧
      tr.MessageSentAt k t2
  by
    have := Trace.attackerKnows_of_messageSentAt
    grind
  simp only [DY.Trace.eventLoggedAt_iff_eventAt?_eq_some]
  simp only [DY.Trace.messageSentAt_iff_messageSentAt?_eq_some]
  let witness :=
    match (Trace.eventAt? SignedDhEvent 15 tr) with
    | some (SignedDhEvent.clientFinish _ _ xPk yPk k) => (xPk, yPk, k)
    | _ => (Comparse.BytesLike.empty, Comparse.BytesLike.empty, Comparse.BytesLike.empty)
  refine ⟨ 15, 17, witness.fst, witness.snd.fst, witness.snd.snd, ?_ ⟩
  native_decide

/--
info: 'DY.Example.SignedDH.compromiseSigKeyAttacker.properties' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compromiseSigKeyAttacker.properties._native.native_decide.ax_1_7]
-/
#guard_msgs in
#print axioms compromiseSigKeyAttacker.properties

end DY.Example.SignedDH
