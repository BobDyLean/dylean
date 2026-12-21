module

import DY.Meta
import DY.Meta.Utils
import Examples.ACME.Specification
import Examples.ACME.WithoutDEO.Instance
public meta import Examples.ACME.WithoutDEO.Instance

namespace DY.Example.ACME.WithoutDEO

public
def honestAttacker: Traceful Unit := do
  let (_, pkHandle, skHandle) ← LongTermKeys.generateKeyPair "ACME PKI" "LetsEncrypt" -- 4
  let (_, oSkHandle) ← Owner.generateKeyPair "Owner" -- 3
  let stHandle ← Owner.claimAddress "Owner" "example.com" oSkHandle -- 2
  let (msgHandle, pendingStHandle) ← LetsEncrypt.initiate "LetsEncrypt" "example.com" skHandle -- 4
  let (dnsEntryHandle, msgHandle') ← Owner.respond "Owner" "LetsEncrypt" msgHandle pkHandle stHandle -- 3
  LetsEncrypt.finish "LetsEncrypt" msgHandle' pendingStHandle dnsEntryHandle -- 1
  return ()

#guard (honestAttacker.run Trace.empty).fst = some ()

-- Future work: we could design a step-like tactic to automate this proof
theorem honestAttacker.preservesReachability
  : honestAttacker.PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold Traceful.PreservesReachability
  intro tr h_tr h_pre
  unfold honestAttacker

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

  apply Traceful.PreservesReachabilityFrom.pure
  · assumption
  grind

set_option trustEvalAsAxioms true in
public
theorem honestAttacker.properties:
  let tr := (honestAttacker.run (Trace.empty)).snd.val
  tr.Reachable transitionSystem ∧
  ∃ t1 t2 oPk,
    t1 < t2 ∧
    tr.EventLoggedAt (AcmeEvent.ownerRegisterAddress "example.com" oPk) t1 ∧
    tr.EventLoggedAt (AcmeEvent.letsEncryptAcceptAddress "example.com" oPk) t2
:= by
  intro tr
  refine ⟨ ?_, ?_ ⟩
  · apply Traceful.reachable_of_preservesReachability honestAttacker.preservesReachability
    grind
  simp only [DY.Trace.eventLoggedAt_iff_eventAt?_eq_some]
  let witness :=
    match (Trace.eventAt? AcmeEvent 7 tr) with
    | some (AcmeEvent.ownerRegisterAddress addr oPk) => oPk
    | _ => Comparse.BytesLike.empty
  refine ⟨ 7, 16, witness, ?_ ⟩
  native_decide

/--
info: 'DY.Example.ACME.WithoutDEO.honestAttacker.properties' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 honestAttacker.properties._native.native_decide.ax_1_6]
-/
#guard_msgs in
#print axioms honestAttacker.properties

end DY.Example.ACME.WithoutDEO
