module

import DY.Meta
import DY.Meta.Utils
import DY.Misc.Nat
import Examples.ACME.Specification
import Examples.ACME.WithDEO.Instance
public meta import Examples.ACME.WithDEO.Instance
public import Examples.ACME.WithDEO.SignDEO

namespace DY.Example.ACME.WithDEO

public
def attacker: Traceful Unit := do
  -- First, a honest run of the protocol happens
  let (_, pkHandle, skHandle) ← LongTermKeys.generateKeyPair "ACME PKI" "LetsEncrypt" -- 4
  let (_, oSkHandle) ← Owner.generateKeyPair "Owner" -- 3
  let stHandle ← Owner.claimAddress "Owner" "example.com" oSkHandle -- 2
  let (msgHandle, pendingStHandle) ← LetsEncrypt.initiate "LetsEncrypt" "example.com" skHandle -- 4
  let (dnsEntryHandle, msgHandle') ← Owner.respond "Owner" "LetsEncrypt" msgHandle pkHandle stHandle -- 3
  LetsEncrypt.finish "LetsEncrypt" msgHandle' pendingStHandle dnsEntryHandle -- 1

  -- start another run of the protocol
  let (msgHandle', pendingStHandle') ← LetsEncrypt.initiate "LetsEncrypt" "example.com" skHandle -- 4

  -- retrieve the signature in the DNS entry through "compromise" (it is public data)
  let dnsEntryMsgHandle ← DnsEntry.compromise dnsEntryHandle -- 2
  let dnsEntryBytes ← Network.receiveMessage dnsEntryMsgHandle
  let dnsEntry: DnsEntry ← Comparse.parse dnsEntryBytes
  let sig := dnsEntry.sig

  -- receive the token
  let msgBytes ← Network.receiveMessage msgHandle'
  let msg: LetsEncryptMessage ← Comparse.parse msgBytes
  let token := msg.token
  -- compute the DEO
  let oSk' := SignDEO.deogen token sig
  let oPk' := Signature.vk oSk'

  let msgHandle ← Network.sendMessage (Comparse.serialize ({address := "example.com", oPk := oPk'}: OwnerMessage)) -- 1
  LetsEncrypt.finish "LetsEncrypt" msgHandle pendingStHandle' dnsEntryHandle -- 1
  return ()

#guard (attacker.run Trace.empty).fst = some ()

-- TODO: move, but where?
theorem liftM_parse.preservesReachability
  {a: Type} [Comparse.ParseableSerializable a]
  (config: TransitionSystem)
  (buf: Bytes)
  : (liftM (Comparse.parse buf): Traceful a).PreservesReachability config (fun _ => True) (fun res _ => Comparse.FormatRel buf res)
:= by
  simp only [Traceful.PreservesReachability, Traceful.PreservesReachabilityFrom, liftM, monadLift, MonadLift.monadLift, Traceful.run_mk]
  grind

-- Future work: we could design a step-like tactic to automate this proof
theorem attacker.preservesReachability
  : attacker.PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold Traceful.PreservesReachability
  intro tr h_tr h_pre
  unfold attacker

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (LongTermKeys.generateKeyPair.transitionSystem "ACME PKI")
  · assumption
  · simp [LongTermKeys.generateKeyPair.transitionSystem]
  intro ⟨ _, pkHandle, skHandle ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Owner.generateKeyPair.transitionSystem)
  · assumption
  · simp [Owner.generateKeyPair.transitionSystem]
  intro ⟨ _, oSkHandle ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Owner.claimAddress.transitionSystem) _ ("Owner", "example.com", oSkHandle)
  · assumption
  · simp [Owner.claimAddress.transitionSystem]
  intro stHandle tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (LetsEncrypt.initiate.transitionSystem) _ ("LetsEncrypt", "example.com", skHandle)
  · assumption
  · simp [LetsEncrypt.initiate.transitionSystem]
  intro ⟨ msgHandle, pendingStHandle ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Owner.respond.transitionSystem) _ ("Owner", "LetsEncrypt", msgHandle, pkHandle, stHandle)
  · assumption
  · simp [Owner.respond.transitionSystem]
  intro ⟨ dnsEntryHandle, msgHandle' ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (LetsEncrypt.finish.transitionSystem) _ ("LetsEncrypt", msgHandle', pendingStHandle, dnsEntryHandle)
  · assumption
  · simp [LetsEncrypt.finish.transitionSystem]
  intro _ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (LetsEncrypt.initiate.transitionSystem) _ ("LetsEncrypt", "example.com", skHandle)
  · assumption
  · simp [LetsEncrypt.initiate.transitionSystem]
  intro ⟨ msgHandle', pendingStHandle' ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (DnsEntry.compromise.transitionSystem) _ (dnsEntryHandle)
  · assumption
  · simp [DnsEntry.compromise.transitionSystem]
  intro dnsEntryMsgHandle tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply Network.receiveMessage.preservesReachability
  · assumption
  · grind
  intro dnsEntryBytes tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply liftM_parse.preservesReachability
  · assumption
  · grind
  intro dnsEntry tr h_post h_tr h_le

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

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Network.transitionSystem)
  · assumption
  · simp only [Comparse.attackerKnows_serialize, OwnerMessage.isWellFormed_eq]
    apply SignDEO.attackerKnows_vk
    apply SignDEO.attackerKnows_deogen
    · grind
    · grind
  intro msgHandle tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (LetsEncrypt.finish.transitionSystem) _ ("LetsEncrypt", msgHandle, pendingStHandle', dnsEntryHandle)
  · assumption
  · simp [LetsEncrypt.finish.transitionSystem]
  intro _ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.pure
  · assumption
  grind

set_option trustEvalAsAxioms true in
public
theorem attacker.properties:
  let tr := (attacker.run (Trace.empty)).snd.val
  tr.Reachable transitionSystem ∧
  ∃ t oPk,
    tr.EventLoggedAt (AcmeEvent.letsEncryptAcceptAddress "example.com" oPk) t ∧
    (∀ t', ¬ tr.EventLoggedAt (AcmeEvent.ownerRegisterAddress "example.com" oPk) t')
:= by
  intro tr
  refine ⟨ ?_, ?_ ⟩
  · apply Traceful.reachable_of_preservesReachability attacker.preservesReachability
    grind
  conv in (∀ t': Nat, _) =>
    rewrite [forall_nat_eq_forall_fin_of_ge tr.length (by grind)]
  simp only [DY.Trace.eventLoggedAt_iff_eventAt?_eq_some]
  let witness :=
    match (Trace.eventAt? AcmeEvent 24 tr) with
    | some (AcmeEvent.letsEncryptAcceptAddress addr oPk) => oPk
    | _ => Comparse.BytesLike.empty
  refine ⟨ 24, witness, ?_ ⟩
  native_decide

/--
info: 'DY.Example.ACME.WithDEO.attacker.properties' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 attacker.properties._native.native_decide.ax_1_7]
-/
#guard_msgs in
#print axioms attacker.properties

end DY.Example.ACME.WithDEO
