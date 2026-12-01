module

import DY.Meta
import DY.Meta.Utils
public import Examples.SignedDH.Specification
public import Examples.SignedDH.Proof
import all Examples.SignedDH.Proof
public import Examples.SignedDH.Instance

namespace DY.Example.SignedDH

public
theorem client_authentication
  (client server: Participant)
  (xPk yPk k: Bytes)
  (time: Nat)
  : ∀ tr: ExecTrace,
    tr.Reachable transitionSystem →
    tr.EventLoggedAt (SignedDhEvent.clientFinish client server xPk yPk k) time →
    (
      let tr_before := tr.prefix time
      tr_before.EventLogged (SignedDhEvent.serverFinish server xPk yPk k) ∨
      (∃ spk, LongTermKeys.LongTermKeyCompromised "SignedDH PKI" server spk tr_before)
    )
:= by
  apply Trace.forall_reachable_of_forall_invariant
  intro tr h_trinv h_ev
  have := Trace.eventInv_of_eventLoggedAt _ _ _ h_trinv h_ev
  simp [ProtocolEvent.EventInv.Invariant, LongTermKeys.label] at this
  grind

/--
info: 'DY.Example.SignedDH.client_authentication' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms client_authentication

public
theorem client_secrecy
  (client server: Participant)
  (xPk yPk k: Bytes)
  : ∀ tr: ExecTrace,
    tr.Reachable transitionSystem →
    k.AttackerKnows tr →
    tr.EventLoggedAt (SignedDhEvent.clientFinish client server xPk yPk k) time →
    (
      let tr_before := tr.prefix time
      (∃ spk, LongTermKeys.LongTermKeyCompromised "SignedDH PKI" server spk tr_before) ∨
      ClientEphemeralStateCompromised client xPk tr ∨
      ServerEphemeralStateCompromised server yPk tr
    )
:= by
  apply Trace.forall_reachable_of_forall_invariant
  intro tr h_trinv h_pub h_ev
  have := Trace.eventInv_of_eventLoggedAt _ _ _ h_trinv h_ev
  simp [ProtocolEvent.EventInv.Invariant] at this
  simp_all [clientLabel, serverLabel, LongTermKeys.label]
  grind

/--
info: 'DY.Example.SignedDH.client_secrecy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms client_secrecy

end DY.Example.SignedDH
