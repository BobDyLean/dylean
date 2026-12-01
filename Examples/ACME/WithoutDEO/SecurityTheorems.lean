module

import DY.Meta
import DY.Meta.Utils
public import Examples.ACME.Specification
public import Examples.ACME.WithoutDEO.Proof
import all Examples.ACME.WithoutDEO.Proof
import all Examples.SignedDH.Proof
public import Examples.ACME.WithoutDEO.Instance

namespace DY.Example.ACME.WithoutDEO

public
theorem owner_authentication
  (address: String) (oPk: Bytes)
  (time: Nat)
  : ∀ tr: ExecTrace,
    tr.Reachable transitionSystem →
    tr.EventLoggedAt (AcmeEvent.letsEncryptAcceptAddress address oPk) time →
    (
      let tr_before := tr.prefix time
      tr_before.EventLogged (AcmeEvent.ownerRegisterAddress address oPk)
    )
:= by
  apply Trace.forall_reachable_of_forall_invariant
  intro tr h_trinv h_ev
  have := Trace.eventInv_of_eventLoggedAt _ _ _ h_trinv h_ev
  simp [ProtocolEvent.EventInv.Invariant] at this
  grind

/--
info: 'DY.Example.ACME.WithoutDEO.owner_authentication' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms owner_authentication

end DY.Example.ACME.WithoutDEO
