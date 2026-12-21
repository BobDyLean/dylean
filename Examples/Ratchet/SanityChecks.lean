module

import DY.Meta
import DY.Meta.Utils
import all Examples.Ratchet.Specification
import Examples.Ratchet.Instance
public meta import Examples.Ratchet.Instance

namespace DY.Example.Ratchet

-- TODO: move, but where?
theorem liftM_parse.preservesReachability
  {a: Type} [Comparse.ParseableSerializable a]
  (config: TransitionSystem)
  (buf: Bytes)
  : (liftM (Comparse.parse buf): Traceful a).PreservesReachability config (fun _ => True) (fun res _ => Comparse.FormatRel buf res)
:= by
  simp only [Traceful.PreservesReachability, Traceful.PreservesReachabilityFrom, liftM, monadLift, MonadLift.monadLift, Traceful.run_mk]
  grind

def honestAttackerLoop (n: Nat) (aliceVkHandle aliceSkHandle bobVkHandle bobSkHandle aliceStHandle bobStHandle: Nat): Traceful Unit := do
  if n = 0 then return () else
  let (bobStHandle, msgHandle) ← sendUpdate "Bob" bobSkHandle bobStHandle
  let aliceStHandle ← processUpdate "Alice" bobVkHandle aliceStHandle msgHandle
  let (aliceStHandle, msgHandle) ← sendUpdate "Alice" aliceSkHandle aliceStHandle
  let bobStHandle ← processUpdate "Bob" aliceVkHandle bobStHandle msgHandle
  honestAttackerLoop (n-1) aliceVkHandle aliceSkHandle bobVkHandle bobSkHandle aliceStHandle bobStHandle

public
def honestAttacker: Traceful Unit := do
  let (_, aliceVkHandle, aliceSkHandle) ← LongTermKeys.generateKeyPair "Ratchet PKI" "Alice" -- 4
  let (_, bobVkHandle, bobSkHandle) ← LongTermKeys.generateKeyPair "Ratchet PKI" "Bob" -- 4

  let (aliceStHandle, msgHandle) ← initiate "Alice" "Bob" aliceSkHandle
  let bobStHandle ← processInitiate "Bob" "Alice" aliceVkHandle msgHandle

  honestAttackerLoop 10 aliceVkHandle aliceSkHandle bobVkHandle bobSkHandle aliceStHandle bobStHandle


#guard (honestAttacker.run Trace.empty).fst = some ()

-- Future work: we could design a step-like tactic to automate this proof
theorem honestAttackerLoop.preservesReachability
  (n: Nat) (aliceVkHandle aliceSkHandle bobVkHandle bobSkHandle aliceStHandle bobStHandle: Nat)
  : (honestAttackerLoop n aliceVkHandle aliceSkHandle bobVkHandle bobSkHandle aliceStHandle bobStHandle).PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold Traceful.PreservesReachability

  intro tr h_tr h_pre
  unfold honestAttackerLoop
  split
  · apply Traceful.PreservesReachabilityFrom.pure
    · assumption
    grind

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (sendUpdate.transitionSystem) _ ("Bob", bobSkHandle, bobStHandle)
  · assumption
  · simp [sendUpdate.transitionSystem]
  intro ⟨ bobStHandle, msgHandle ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (processUpdate.transitionSystem) _ ("Alice", bobVkHandle, aliceStHandle, msgHandle)
  · assumption
  · simp [processUpdate.transitionSystem]
  intro aliceStHandle tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (sendUpdate.transitionSystem) _ ("Alice", aliceSkHandle, aliceStHandle)
  · assumption
  · simp [sendUpdate.transitionSystem]
  intro ⟨ aliceStHandle, msgHandle ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (processUpdate.transitionSystem) _ ("Bob", aliceVkHandle, bobStHandle, msgHandle)
  · assumption
  · simp [processUpdate.transitionSystem]
  intro aliceStHandle tr h_post h_tr h_le

  apply honestAttackerLoop.preservesReachability
  · assumption
  grind

-- Future work: we could design a step-like tactic to automate this proof
theorem honestAttacker.preservesReachability
  : honestAttacker.PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold Traceful.PreservesReachability
  intro tr h_tr h_pre
  unfold honestAttacker

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (LongTermKeys.generateKeyPair.transitionSystem "Ratchet PKI")
  · assumption
  · simp [LongTermKeys.generateKeyPair.transitionSystem]
  intro ⟨ _, aliceVkHandle, aliceSkHandle ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (LongTermKeys.generateKeyPair.transitionSystem "Ratchet PKI")
  · assumption
  · simp [LongTermKeys.generateKeyPair.transitionSystem]
  intro ⟨ _, bobVkHandle, bobSkHandle ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (initiate.transitionSystem) _ ("Alice", "Bob", aliceSkHandle)
  · assumption
  · simp [initiate.transitionSystem]
  intro ⟨ aliceStHandle, msgHandle ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (processInitiate.transitionSystem) _ ("Bob", "Alice", aliceVkHandle, msgHandle)
  · assumption
  · simp [processInitiate.transitionSystem]
  intro bobStHandle tr h_post h_tr h_le

  apply honestAttackerLoop.preservesReachability
  · assumption
  grind

set_option trustEvalAsAxioms true in
public
theorem honestAttacker.properties:
  let tr := (honestAttacker.run (Trace.empty)).snd.val
  tr.Reachable transitionSystem ∧
  ∃ t1 t2 transcript k,
    transcript.length = 21 ∧
    t1 < t2 ∧
    tr.EventLoggedAt (RatchetEvent.sendUpdate "Alice" "Bob" transcript k) t1 ∧
    tr.EventLoggedAt (RatchetEvent.receiveUpdate "Bob" "Alice" transcript k) t2
:= by
  intro tr
  refine ⟨ ?_, ?_ ⟩
  · apply Traceful.reachable_of_preservesReachability honestAttacker.preservesReachability
    grind
  simp only [DY.Trace.eventLoggedAt_iff_eventAt?_eq_some]
  let witness :=
    match (Trace.eventAt? RatchetEvent 153 tr) with
    | some (RatchetEvent.receiveUpdate _ _ transcript k) => (transcript, k)
    | _ => ([], Comparse.BytesLike.empty)
  refine ⟨ 150, 153, witness.fst, witness.snd, ?_ ⟩
  native_decide

/--
info: 'DY.Example.Ratchet.honestAttacker.properties' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 honestAttacker.properties._native.native_decide.ax_1_6]
-/
#guard_msgs in
#print axioms honestAttacker.properties

public
def compromiseStateMyTurnAttacker: Traceful Unit := do
  honestAttacker
  let stHandle := 154

  let compromiseHandle ← StateMyTurn.compromise stHandle
  let globalStBytes ← Network.receiveMessage compromiseHandle
  let globalSt: PersistentLocalState.LocalState StateMyTurn ← Comparse.parse globalStBytes
  let st: StateMyTurn := globalSt.state
  let _ ← Network.sendMessage st.k

#guard (compromiseStateMyTurnAttacker.run Trace.empty).fst = some ()

-- Future work: we could design a step-like tactic to automate this proof
theorem compromiseStateMyTurnAttacker.preservesReachability
  : compromiseStateMyTurnAttacker.PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold Traceful.PreservesReachability
  intro tr h_tr h_pre
  unfold compromiseStateMyTurnAttacker

  apply Traceful.PreservesReachabilityFrom.bind
  · apply honestAttacker.preservesReachability
  · assumption
  · grind
  intro _ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (StateMyTurn.compromise.transitionSystem)
  · assumption
  · simp [StateMyTurn.compromise.transitionSystem]
  intro compromiseHandle tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply Network.receiveMessage.preservesReachability
  · assumption
  · grind
  intro globalStBytes tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply liftM_parse.preservesReachability
  · assumption
  · grind
  intro globalSt tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Network.transitionSystem)
  · assumption
  · grind
  intro _ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.pure
  · assumption
  grind

set_option trustEvalAsAxioms true in
public
theorem compromiseStateMyTurnAttacker.properties:
  let tr := (compromiseStateMyTurnAttacker.run (Trace.empty)).snd.val
  tr.Reachable transitionSystem ∧
  ∃ t transcript k,
    transcript.length = 21 ∧
    tr.EventLoggedAt (RatchetEvent.receiveUpdate "Bob" "Alice" transcript k) t ∧
    k.AttackerKnows tr
:= by
  intro tr
  refine ⟨ ?_, ?_ ⟩
  · apply Traceful.reachable_of_preservesReachability compromiseStateMyTurnAttacker.preservesReachability
    grind
  suffices
    ∃ t t2 transcript k,
      transcript.length = 21 ∧
      tr.EventLoggedAt (RatchetEvent.receiveUpdate "Bob" "Alice" transcript k) t ∧
      tr.MessageSentAt k t2
  by
    have := Trace.attackerKnows_of_messageSentAt
    grind
  simp only [DY.Trace.eventLoggedAt_iff_eventAt?_eq_some]
  simp only [DY.Trace.messageSentAt_iff_messageSentAt?_eq_some]
  let witness :=
    match (Trace.eventAt? RatchetEvent 153 tr) with
    | some (RatchetEvent.receiveUpdate _ _ transcript k) => (transcript, k)
    | _ => ([], Comparse.BytesLike.empty)
  refine ⟨ 153, 157, witness.fst, witness.snd, ?_ ⟩
  native_decide

/--
info: 'DY.Example.Ratchet.compromiseStateMyTurnAttacker.properties' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compromiseStateMyTurnAttacker.properties._native.native_decide.ax_1_7]
-/
#guard_msgs in
#print axioms compromiseStateMyTurnAttacker.properties

public
def compromiseStateOtherTurnAttacker: Traceful Unit := do
  honestAttacker
  let stHandle := 151

  let compromiseHandle ← StateOtherTurn.compromise stHandle
  let globalStBytes ← Network.receiveMessage compromiseHandle
  let globalSt: PersistentLocalState.LocalState StateOtherTurn ← Comparse.parse globalStBytes
  let st := globalSt.state
  let _ ← Network.sendMessage st.k

#guard (compromiseStateOtherTurnAttacker.run Trace.empty).fst = some ()

-- Future work: we could design a step-like tactic to automate this proof
theorem compromiseStateOtherTurnAttacker.preservesReachability
  : compromiseStateOtherTurnAttacker.PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold Traceful.PreservesReachability
  intro tr h_tr h_pre
  unfold compromiseStateOtherTurnAttacker

  apply Traceful.PreservesReachabilityFrom.bind
  · apply honestAttacker.preservesReachability
  · assumption
  · grind
  intro _ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (StateOtherTurn.compromise.transitionSystem)
  · assumption
  · simp [StateOtherTurn.compromise.transitionSystem]
  intro compromiseHandle tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply Network.receiveMessage.preservesReachability
  · assumption
  · grind
  intro globalStBytes tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply liftM_parse.preservesReachability
  · assumption
  · grind
  intro globalSt tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Network.transitionSystem)
  · assumption
  · grind
  intro _ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.pure
  · assumption
  grind

set_option trustEvalAsAxioms true in
public
theorem compromiseStateOtherTurnAttacker.properties:
  let tr := (compromiseStateOtherTurnAttacker.run (Trace.empty)).snd.val
  tr.Reachable transitionSystem ∧
  ∃ t transcript k,
    transcript.length = 21 ∧
    tr.EventLoggedAt (RatchetEvent.receiveUpdate "Bob" "Alice" transcript k) t ∧
    k.AttackerKnows tr
:= by
  intro tr
  refine ⟨ ?_, ?_ ⟩
  · apply Traceful.reachable_of_preservesReachability compromiseStateOtherTurnAttacker.preservesReachability
    grind
  suffices
    ∃ t t2 transcript k,
      transcript.length = 21 ∧
      tr.EventLoggedAt (RatchetEvent.receiveUpdate "Bob" "Alice" transcript k) t ∧
      tr.MessageSentAt k t2
  by
    have := Trace.attackerKnows_of_messageSentAt
    grind
  simp only [DY.Trace.eventLoggedAt_iff_eventAt?_eq_some]
  simp only [DY.Trace.messageSentAt_iff_messageSentAt?_eq_some]
  let witness :=
    match (Trace.eventAt? RatchetEvent 153 tr) with
    | some (RatchetEvent.receiveUpdate _ _ transcript k) => (transcript, k)
    | _ => ([], Comparse.BytesLike.empty)
  refine ⟨ 153, 157, witness.fst, witness.snd, ?_ ⟩
  native_decide

/--
info: 'DY.Example.Ratchet.compromiseStateOtherTurnAttacker.properties' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compromiseStateOtherTurnAttacker.properties._native.native_decide.ax_1_7]
-/
#guard_msgs in
#print axioms compromiseStateOtherTurnAttacker.properties

def compromiseSigKeyAttackerLoop (n: Nat) (aliceVkHandle aliceSkHandle bobVkHandle aliceStHandle: Nat) (bobSigKey aliceDhPk transcriptHash k: Bytes): Traceful Unit := do
  if n = 0 then return () else

  let bobDhSk ← Random.attackerGenRand 32
  let bobDhPk := DiffieHellman.dhPk bobDhSk

  let transcriptElement: TranscriptElement := { recipient := "Alice", dhPk := bobDhPk }
  let transcriptHash := computeTranscriptHash transcriptHash transcriptElement

  let sigNonce ← Random.attackerGenRand 32
  let sig := Signature.sign bobSigKey sigNonce (Comparse.serialize ({transcriptHash}: SigInput))

  let dhss := DiffieHellman.dh aliceDhPk bobDhSk
  let k := KdfExpand.kdfExpand (KdfExtract.kdfExtract dhss k) transcriptHash 32
  let msgHandle ← Network.sendMessage (Comparse.serialize ({ dhPk := bobDhPk, sig } : Message)) -- 1
  let _ ← Network.sendMessage k

  let aliceStHandle ← processUpdate "Alice" bobVkHandle aliceStHandle msgHandle
  let (aliceStHandle, msgHandle) ← sendUpdate "Alice" aliceSkHandle aliceStHandle

  let msgBytes ← Network.receiveMessage msgHandle
  let msg: Message ← Comparse.parse msgBytes

  let transcriptElement: TranscriptElement := { recipient := "Bob", dhPk := msg.dhPk }
  let transcriptHash := computeTranscriptHash transcriptHash transcriptElement

  let dhss := DiffieHellman.dh msg.dhPk bobDhSk
  let k := KdfExpand.kdfExpand (KdfExtract.kdfExtract dhss k) transcriptHash 32

  let _ ← Network.sendMessage k

  compromiseSigKeyAttackerLoop (n-1) aliceVkHandle aliceSkHandle bobVkHandle aliceStHandle bobSigKey msg.dhPk transcriptHash k

public
def compromiseSigKeyAttacker: Traceful Unit := do
  let (_, aliceVkHandle, aliceSkHandle) ← LongTermKeys.generateKeyPair "Ratchet PKI" "Alice" -- 4
  let (_, bobVkHandle, bobSkHandle) ← LongTermKeys.generateKeyPair "Ratchet PKI" "Bob" -- 4

  let (aliceStHandle, msgHandle) ← initiate "Alice" "Bob" aliceSkHandle
  let _ ← processInitiate "Bob" "Alice" aliceVkHandle msgHandle

  let compromiseHandle ← LongTermKeys.compromisePrivateKey "Ratchet PKI" bobSkHandle -- 2
  let globalStSigkeyBytes ← Network.receiveMessage compromiseHandle
  let globalStSigkey: PersistentLocalState.LocalState (LongTermKeys.SecretKeyState "Ratchet PKI") ← Comparse.parse globalStSigkeyBytes
  let bobSigKey := globalStSigkey.state.sk

  let msgBytes ← Network.receiveMessage msgHandle
  let msg: Message ← Comparse.parse msgBytes

  let transcriptElement: TranscriptElement := { recipient := "Bob", dhPk := msg.dhPk }
  let transcriptHash := computeTranscriptHash initialTranscriptHash transcriptElement

  compromiseSigKeyAttackerLoop 10 aliceVkHandle aliceSkHandle bobVkHandle aliceStHandle bobSigKey msg.dhPk transcriptHash firstKey

#guard (compromiseSigKeyAttacker.run Trace.empty).fst = some ()

-- Future work: we could design a step-like tactic to automate this proof
theorem compromiseSigKeyAttackerLoop.preservesReachability
  (n: Nat)
  (aliceVkHandle aliceSkHandle bobVkHandle aliceStHandle: Nat)
  (bobSigKey aliceDhPk transcriptHash k: Bytes)
  : (compromiseSigKeyAttackerLoop n aliceVkHandle aliceSkHandle bobVkHandle aliceStHandle bobSigKey aliceDhPk transcriptHash k).PreservesReachability transitionSystem (fun tr => bobSigKey.AttackerKnows tr ∧ aliceDhPk.AttackerKnows tr ∧ transcriptHash.AttackerKnows tr ∧ k.AttackerKnows tr) (fun _ _ => True)
:= by
  unfold Traceful.PreservesReachability
  intro tr h_tr h_pre
  unfold compromiseSigKeyAttackerLoop
  split
  · apply Traceful.PreservesReachabilityFrom.pure
    · assumption
    grind

  apply Traceful.PreservesReachabilityFrom.bind
  · apply Random.attackerGenRand.preservesReachability
  · grind
  · grind
  intro bobDhSk tr h_post h_tr h_le

  lift_lets
  intro bobDhPk
  have: bobDhPk.AttackerKnows tr := by apply DiffieHellman.attackerKnows_dhPk; grind
  intro transcriptElement
  intro transcriptHash
  have: transcriptHash.AttackerKnows tr := by
    subst transcriptHash
    unfold computeTranscriptHash
    apply Hash.attackerKnows_hash
    grind
  intro dhss
  have: dhss.AttackerKnows tr := by apply DiffieHellman.attackerKnows_dh <;> grind
  intro k
  have: k.AttackerKnows tr := by
    apply KdfExpand.attackerKnows_kdfExpand
    · apply KdfExtract.attackerKnows_kdfExtract <;> grind
    grind

  apply Traceful.PreservesReachabilityFrom.bind
  · apply Random.attackerGenRand.preservesReachability
  · grind
  · grind
  intro sigNonce tr h_post h_tr h_le
  have: bobSigKey.AttackerKnows tr := by grind

  lift_lets
  intro sig
  have: sig.AttackerKnows tr := by apply Signature.attackerKnows_sign <;> grind

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Network.transitionSystem)
  · assumption
  · grind
  intro msgHandle tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Network.transitionSystem)
  · assumption
  · grind
  intro _ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (processUpdate.transitionSystem) _ ("Alice", bobVkHandle, aliceStHandle, msgHandle)
  · assumption
  · simp [processUpdate.transitionSystem]
  intro aliceStHandle tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (sendUpdate.transitionSystem) _ ("Alice", aliceSkHandle, aliceStHandle)
  · assumption
  · simp [sendUpdate.transitionSystem]
  intro ⟨ aliceStHandle, msgHandle ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply Network.receiveMessage.preservesReachability
  · assumption
  · grind
  intro msgBytes tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply liftM_parse.preservesReachability
  · assumption
  · grind
  intro msg tr h_post h_tr h_le

  lift_lets
  intro transcriptElement
  intro transcriptHash
  have: transcriptHash.AttackerKnows tr := by
    subst transcriptHash
    unfold computeTranscriptHash
    apply Hash.attackerKnows_hash
    grind (ematch := 10)
  intro dhss
  have: dhss.AttackerKnows tr := by apply DiffieHellman.attackerKnows_dh <;> grind (ematch := 10)
  intro k
  have: k.AttackerKnows tr := by
    apply KdfExpand.attackerKnows_kdfExpand
    · apply KdfExtract.attackerKnows_kdfExtract <;> grind (ematch := 10)
    grind

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Network.transitionSystem)
  · assumption
  · grind
  intro _ tr h_post h_tr h_le

  apply compromiseSigKeyAttackerLoop.preservesReachability
  · assumption
  grind (ematch := 10)

-- Future work: we could design a step-like tactic to automate this proof
theorem compromiseSigKeyAttacker.preservesReachability
  : compromiseSigKeyAttacker.PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold Traceful.PreservesReachability
  intro tr h_tr h_pre
  unfold compromiseSigKeyAttacker

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (LongTermKeys.generateKeyPair.transitionSystem "Ratchet PKI")
  · assumption
  · simp [LongTermKeys.generateKeyPair.transitionSystem]
  intro ⟨ _, aliceVkHandle, aliceSkHandle ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (LongTermKeys.generateKeyPair.transitionSystem "Ratchet PKI")
  · assumption
  · simp [LongTermKeys.generateKeyPair.transitionSystem]
  intro ⟨ _, bobVkHandle, bobSkHandle ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (initiate.transitionSystem) _ ("Alice", "Bob", aliceSkHandle)
  · assumption
  · simp [initiate.transitionSystem]
  intro ⟨ aliceStHandle, msgHandle ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (processInitiate.transitionSystem) _ ("Bob", "Alice", aliceVkHandle, msgHandle)
  · assumption
  · simp [processInitiate.transitionSystem]
  intro _ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (LongTermKeys.compromisePrivateKey.transitionSystem "Ratchet PKI")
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
  · apply Network.receiveMessage.preservesReachability
  · assumption
  · grind
  intro msgBytes tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply liftM_parse.preservesReachability
  · assumption
  · grind
  intro msg tr h_post h_tr h_le

  apply compromiseSigKeyAttackerLoop.preservesReachability
  · assumption
  repeat' apply And.intro
  · grind (ematch := 10)
  · grind (ematch := 10)
  · unfold computeTranscriptHash
    apply Hash.attackerKnows_hash
    have: initialTranscriptHash.AttackerKnows tr := by
      unfold initialTranscriptHash
      simp only [Comparse.BytesLike.empty]
      apply Literal.attackerKnows_literalToBytes
    grind
  · unfold firstKey
    apply Literal.attackerKnows_literalToBytes

set_option trustEvalAsAxioms true in
public
theorem compromiseSigKeyAttacker.properties:
  let tr := (compromiseSigKeyAttacker.run (Trace.empty)).snd.val
  tr.Reachable transitionSystem ∧
  ∃ t transcript k,
    transcript.length = 21 ∧
    tr.EventLoggedAt (RatchetEvent.sendUpdate "Alice" "Bob" transcript k) t ∧
    k.AttackerKnows tr
:= by
  intro tr
  refine ⟨ ?_, ?_ ⟩
  · apply Traceful.reachable_of_preservesReachability compromiseSigKeyAttacker.preservesReachability
    grind
  suffices
    ∃ t t2 transcript k,
      transcript.length = 21 ∧
      tr.EventLoggedAt (RatchetEvent.sendUpdate "Alice" "Bob" transcript k) t ∧
      tr.MessageSentAt k t2
  by
    have := Trace.attackerKnows_of_messageSentAt
    grind
  simp only [DY.Trace.eventLoggedAt_iff_eventAt?_eq_some]
  simp only [DY.Trace.messageSentAt_iff_messageSentAt?_eq_some]
  let witness :=
    match (Trace.eventAt? RatchetEvent 153 tr) with
    | some (RatchetEvent.sendUpdate _ _ transcript k) => (transcript, k)
    | _ => ([], Comparse.BytesLike.empty)
  refine ⟨ 153, 156, witness.fst, witness.snd, ?_ ⟩
  native_decide

/--
info: 'DY.Example.Ratchet.compromiseSigKeyAttacker.properties' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compromiseSigKeyAttacker.properties._native.native_decide.ax_1_7]
-/
#guard_msgs in
#print axioms compromiseSigKeyAttacker.properties

end DY.Example.Ratchet
