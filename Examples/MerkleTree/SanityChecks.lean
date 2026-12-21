module

import DY.Meta
import DY.Meta.Utils
import DY.Misc.Nat
public import Examples.MerkleTree.Specification
public import Examples.MerkleTree.Proof
import all Examples.MerkleTree.Proof
public import Examples.MerkleTree.Instance
public meta import Examples.MerkleTree.Instance

namespace DY.Example.MerkleTree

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
  let (_, pkHandle, skHandle) ← LongTermKeys.generateKeyPair "MerkleTree PKI" "Bob" -- 4
  let msgHandle0 ← Network.sendMessage (Literal.literalToBytes "foo 0".toByteArray) -- 1
  let msgHandle1 ← Network.sendMessage (Literal.literalToBytes "bar 1".toByteArray) -- 1
  let msgHandle2 ← Network.sendMessage (Literal.literalToBytes "baz 2".toByteArray) -- 1
  let msgHandle3 ← Network.sendMessage (Literal.literalToBytes "qux 3".toByteArray) -- 1
  let msgHandle4 ← Network.sendMessage (Literal.literalToBytes "quux 4".toByteArray) -- 1
  let (msgSigHandle, stHandle) ← Server.authenticate "Bob" [msgHandle0, msgHandle1, msgHandle2, msgHandle3, msgHandle4] skHandle -- 8
  let msgInclHandle ← Server.proveInclusion "Bob" 3 stHandle -- 1
  Client.checkInclusion "Bob" msgSigHandle msgInclHandle pkHandle -- 1
  return ()

-- Future work: we could design a step-like tactic to automate this proof
theorem honestAttacker.preservesReachability
  : honestAttacker.PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold Traceful.PreservesReachability
  intro tr h_tr h_pre
  unfold honestAttacker

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (LongTermKeys.generateKeyPair.transitionSystem "MerkleTree PKI")
  · assumption
  · simp [LongTermKeys.generateKeyPair.transitionSystem]
  intro ⟨ _, pkHandle, skHandle ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Network.transitionSystem)
  · assumption
  · simp [Literal.attackerKnows_literalToBytes]
  intro msgHandle1 tr h_post h_tr tr_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Network.transitionSystem)
  · assumption
  · simp [Literal.attackerKnows_literalToBytes]
  intro msgHandle2 tr h_post h_tr tr_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Network.transitionSystem)
  · assumption
  · simp [Literal.attackerKnows_literalToBytes]
  intro msgHandle3 tr h_post h_tr tr_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Network.transitionSystem)
  · assumption
  · simp [Literal.attackerKnows_literalToBytes]
  intro msgHandle4 tr h_post h_tr tr_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Network.transitionSystem)
  · assumption
  · simp [Literal.attackerKnows_literalToBytes]
  intro msgHandle5 tr h_post h_tr tr_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Server.authenticate.transitionSystem) _ ("Bob", [msgHandle1, msgHandle2, msgHandle3, msgHandle4, msgHandle5], skHandle)
  · assumption
  · simp [Server.authenticate.transitionSystem]
  intro ⟨ msgSigHandle, stHandle ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Server.proveInclusion.transitionSystem) _ ("Bob", 3, stHandle)
  · assumption
  · simp [Server.proveInclusion.transitionSystem]
  intro msgInclHandle tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Client.checkInclusion.transitionSystem) _ ("Bob", msgSigHandle, msgInclHandle, pkHandle)
  · assumption
  · simp [Client.checkInclusion.transitionSystem]
  intro _ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.pure
  · assumption
  grind

set_option trustEvalAsAxioms true in
public
theorem honestAttacker.properties:
  let tr := (honestAttacker.run (Trace.empty)).snd.val
  tr.Reachable transitionSystem ∧
  ∃ (t1 t2: Nat) (msg: Bytes),
    t1 < t2 ∧
    tr.EventLoggedAt (MerkleTreeEvent.serverAuthenticated "Bob" msg) t1 ∧
    tr.EventLoggedAt (MerkleTreeEvent.clientAccept "Bob" msg) t2
:= by
  intro tr
  refine ⟨ ?_, ?_ ⟩
  · apply Traceful.reachable_of_preservesReachability honestAttacker.preservesReachability
    grind
  refine ⟨ 12, 18, (Literal.literalToBytes "qux 3".toByteArray), ?_ ⟩
  simp only [DY.Trace.eventLoggedAt_iff_eventAt?_eq_some]
  native_decide

/--
info: 'DY.Example.MerkleTree.honestAttacker.properties' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 honestAttacker.properties._native.native_decide.ax_1_2]
-/
#guard_msgs in
#print axioms honestAttacker.properties

public
def compromiseSigKeyAttacker: Traceful Unit := do
  let (_, pkHandle, skHandle) ← LongTermKeys.generateKeyPair "MerkleTree PKI" "Bob" -- 4

  let compromiseHandle ← LongTermKeys.compromisePrivateKey "MerkleTree PKI" skHandle -- 2
  let globalStSigkeyBytes ← Network.receiveMessage compromiseHandle
  let globalStSigkey: PersistentLocalState.LocalState (LongTermKeys.SecretKeyState "SignedDH PKI") ← Comparse.parse globalStSigkeyBytes
  let sigKey := globalStSigkey.state.sk


  let msg0 := (Literal.literalToBytes "foo 0".toByteArray)
  let msg1 := (Literal.literalToBytes "bar 1".toByteArray)
  let msg2 := (Literal.literalToBytes "baz 2".toByteArray)
  let msg3 := (Literal.literalToBytes "qux 3".toByteArray)
  let msg4 := (Literal.literalToBytes "quux 4".toByteArray)
  let elements := [msg0, msg1, msg2, msg3, msg4, msg4]

  let rootHash := merkleTreeHash (.bytes) elements
  let tbs: SignedRootHashTBS := { rootHash, length := elements.length }
  let tbsBytes: Bytes := Comparse.serialize tbs
  let sigNonce ← Random.attackerGenRand 32
  let sig := Signature.sign sigKey sigNonce tbsBytes

  let msgSig: SignedRootHash := { tbs, sig }
  let msgSigHandle ← Network.sendMessage (Comparse.serialize msgSig)

  let msgIncl: ElementAndInclusionProof := {
    element := elements[4]
    i := 4
    inclusionProof := mkInclusionProof (.bytes) elements 4 (by grind)
  }
  let msgInclHandle ← Network.sendMessage (Comparse.serialize msgIncl)

  Client.checkInclusion "Bob" msgSigHandle msgInclHandle pkHandle -- 1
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
  · apply TransitionSystem.preservesReachability_step (LongTermKeys.generateKeyPair.transitionSystem "MerkleTree PKI")
  · assumption
  · simp [LongTermKeys.generateKeyPair.transitionSystem]
  intro ⟨ _, pkHandle, skHandle ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (LongTermKeys.compromisePrivateKey.transitionSystem "MerkleTree PKI")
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
  · apply Random.attackerGenRand.preservesReachability
  · grind
  · grind
  intro sigNonce tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Network.transitionSystem)
  · assumption
  · simp only [Comparse.attackerKnows_serialize, SignedRootHash.isWellFormed_eq]
    apply And.intro
    · simp only [SignedRootHashTBS.isWellFormed_eq]
      apply pred_merkleTreeHash _ _ (Bytes.AttackerKnows · tr)
      · intro b h_b
        apply Hash.attackerKnows_hash
        grind
      simp [Literal.attackerKnows_literalToBytes]
    apply Signature.attackerKnows_sign
    · grind
    · grind
    · simp only [Comparse.attackerKnows_serialize, SignedRootHashTBS.isWellFormed_eq]
      apply pred_merkleTreeHash _ _ (Bytes.AttackerKnows · tr)
      · intro b h_b
        apply Hash.attackerKnows_hash
        grind
      simp [Literal.attackerKnows_literalToBytes]
  intro msgSigHandle tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Network.transitionSystem)
  · assumption
  · simp only [Comparse.attackerKnows_serialize, ElementAndInclusionProof.isWellFormed_eq]
    apply And.intro
    · simp [Literal.attackerKnows_literalToBytes]
    apply pred_mkInclusionProof _ _ _ _ (Bytes.AttackerKnows · tr)
    · intro b h_b
      apply Hash.attackerKnows_hash
      grind
    simp [Literal.attackerKnows_literalToBytes]
  intro msgInclHandle tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Client.checkInclusion.transitionSystem) _ ("Bob", msgSigHandle, msgInclHandle, pkHandle)
  · assumption
  · simp [Client.checkInclusion.transitionSystem]
  intro _ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.pure
  · assumption
  grind

set_option trustEvalAsAxioms true in
public
theorem compromiseSigKeyAttacker.properties:
  let tr := (compromiseSigKeyAttacker.run (Trace.empty)).snd.val
  tr.Reachable transitionSystem ∧
  ∃ t1 element,
    tr.EventLoggedAt (MerkleTreeEvent.clientAccept "Bob" element) t1 ∧
    (∀ t2, ¬ (tr.EventLoggedAt (MerkleTreeEvent.serverAuthenticated "Bob" element) t2))
:= by
  intro tr
  refine ⟨ ?_, ?_ ⟩
  · apply Traceful.reachable_of_preservesReachability compromiseSigKeyAttacker.preservesReachability
    grind
  conv in (∀ t': Nat, _) =>
    rewrite [forall_nat_eq_forall_fin_of_ge tr.length (by grind)]
  simp only [DY.Trace.eventLoggedAt_iff_eventAt?_eq_some]
  refine ⟨ 10, (Literal.literalToBytes "quux 4".toByteArray), ?_ ⟩
  native_decide

/--
info: 'DY.Example.MerkleTree.compromiseSigKeyAttacker.properties' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 compromiseSigKeyAttacker.properties._native.native_decide.ax_1_3]
-/
#guard_msgs in
#print axioms compromiseSigKeyAttacker.properties

end DY.Example.MerkleTree
