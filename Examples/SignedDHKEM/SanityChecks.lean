module

import DY.Meta
import DY.Meta.Utils
import Examples.SignedDHKEM.Specification
import Examples.SignedDHKEM.Instance
public meta import Examples.SignedDHKEM.Instance

namespace DY.Example.SignedDHKEM

-- TODO: move, but where?
theorem liftM_parse.preservesReachability
  {a: Type} [Comparse.ParseableSerializable a]
  (config: TransitionSystem)
  (buf: Bytes)
  : (liftM (Comparse.parse buf): Traceful a).PreservesReachability config (fun _ => True) (fun res _ => Comparse.FormatRel buf res)
:= by
  simp only [Traceful.PreservesReachability, Traceful.PreservesReachabilityFrom, liftM, monadLift, MonadLift.monadLift, Traceful.run_mk]
  grind

theorem liftM_kemDecap.preservesReachability
  (config: TransitionSystem)
  (sk cipher: Bytes)
  : (liftM (KEM.kemDecap sk cipher): Traceful Bytes).PreservesReachability config (fun tr => sk.AttackerKnows tr ∧ cipher.AttackerKnows tr) (fun res tr => res.AttackerKnows tr)
:= by
  simp only [Traceful.PreservesReachability, Traceful.PreservesReachabilityFrom, liftM, monadLift, MonadLift.monadLift, Traceful.run_mk]
  intro tr h_reach h_pre
  apply And.intro
  · grind
  have := KEM.attackerKnows_kemDecap sk cipher tr (by grind) (by grind)
  grind

public
def honestAttacker: Traceful Unit := do
  let (_, pkHandle, skHandle) ← LongTermKeys.generateKeyPair "SignedDHKEM PKI" "Bob" -- 4
  let (dhStClientHandle, kemStClientHandle, msgClientHandle) ← Client.initiate "Alice" -- 6
  let (_stServerHandle, msgServerHandle) ← Server.receive "Bob" skHandle msgClientHandle -- 6
  let _ ← Client.finish "Alice" "Bob" pkHandle msgServerHandle dhStClientHandle kemStClientHandle -- 2

#guard (honestAttacker.run Trace.empty).fst = some ()

-- Future work: we could design a step-like tactic to automate this proof
theorem honestAttacker.preservesReachability
  : honestAttacker.PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold Traceful.PreservesReachability
  intro tr h_tr h_pre
  unfold honestAttacker

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (LongTermKeys.generateKeyPair.transitionSystem "SignedDHKEM PKI")
  · assumption
  · simp [LongTermKeys.generateKeyPair.transitionSystem]
  intro ⟨ _, tsPk, tsSk ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Client.initiate.transitionSystem)
  · assumption
  · simp [Client.initiate.transitionSystem]
  intro ⟨ dhStClientHandle, kemStClientHandle, msgClientHandle ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Server.receive.transitionSystem) _ ("Bob", tsSk, msgClientHandle)
  · assumption
  · simp [Server.receive.transitionSystem]
  intro ⟨ _, tsMsgServer ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Client.finish.transitionSystem) _ ("Alice", "Bob", tsPk, tsMsgServer, dhStClientHandle, kemStClientHandle)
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
  ∃ t1 t2 xPk yPk zPk k,
    t1 < t2 ∧
    tr.EventLoggedAt (SignedDhKemEvent.serverFinish "Bob" xPk yPk zPk k) t1 ∧
    tr.EventLoggedAt (SignedDhKemEvent.clientFinish "Alice" "Bob" xPk yPk zPk k) t2
:= by
  intro tr
  refine ⟨ ?_, ?_ ⟩
  · apply Traceful.reachable_of_preservesReachability honestAttacker.preservesReachability
    grind
  simp only [DY.Trace.eventLoggedAt_iff_eventAt?_eq_some]
  let witness :=
    match (Trace.eventAt? SignedDhKemEvent 13 tr) with
    | some (SignedDhKemEvent.serverFinish _ xPk yPk zPk k) => (xPk, yPk, zPk, k)
    | _ => (Comparse.BytesLike.empty, Comparse.BytesLike.empty, Comparse.BytesLike.empty, Comparse.BytesLike.empty)
  refine ⟨ 13, 16, witness.fst, witness.snd.fst, witness.snd.snd.fst, witness.snd.snd.snd, ?_ ⟩
  native_decide

/--
info: 'DY.Example.SignedDHKEM.honestAttacker.properties' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 honestAttacker.properties._native.native_decide.ax_1_6]
-/
#guard_msgs in
#print axioms honestAttacker.properties

public
def breakDhAndKemAttacker: Traceful Unit := do
  honestAttacker
  let msgClientHandle := 9
  let msgServerHandle := 15

  let msgClientBytes ← Network.receiveMessage msgClientHandle
  let msgClient: ClientMessage ← Comparse.parse msgClientBytes
  let msgServerBytes ← Network.receiveMessage msgServerHandle
  let msgServer: ServerMessage ← Comparse.parse msgServerBytes

  let xPkHandle ← Network.sendMessage msgClient.xPk
  let xSkHandle ← DiffieHellman'.Broken.breakDhPk xPkHandle
  let xSk ← Network.receiveMessage xSkHandle

  let zPkHandle ← Network.sendMessage msgClient.zPk
  let zSkHandle ← KEM.Broken.breakKemPk zPkHandle
  let zSk ← Network.receiveMessage zSkHandle

  let dhss := DiffieHellman'.dh msgServer.yPk xSk
  let kemss ← KEM.kemDecap zSk msgServer.ct
  let k := Hash.hash (Concat.concat dhss kemss)
  let _ ← Network.sendMessage k
  return ()

#guard (breakDhAndKemAttacker.run Trace.empty).fst = some ()

-- Future work: we could design a step-like tactic to automate this proof
theorem breakDhAndKemAttacker.preservesReachability
  : breakDhAndKemAttacker.PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold Traceful.PreservesReachability
  intro tr h_tr h_pre
  unfold breakDhAndKemAttacker

  apply Traceful.PreservesReachabilityFrom.bind
  · apply honestAttacker.preservesReachability
  · assumption
  · grind
  intro _ tr h_post h_tr h_le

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
  · grind
  intro xPkHandle tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (DiffieHellman'.Broken.breakDhPk.transitionSystem)
  · assumption
  · simp [DiffieHellman'.Broken.breakDhPk.transitionSystem]
  intro xSkHandle tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply Network.receiveMessage.preservesReachability
  · assumption
  · grind
  intro xSk tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Network.transitionSystem)
  · assumption
  · grind
  intro zPkHandle tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (KEM.Broken.breakKemPk.transitionSystem)
  · assumption
  · simp [KEM.Broken.breakKemPk.transitionSystem]
  intro zSkHandle tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply Network.receiveMessage.preservesReachability
  · assumption
  · grind
  intro zSk tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply liftM_kemDecap.preservesReachability
  · assumption
  · apply And.intro
    · grind
    · grind (gen := 50)
  intro kemss tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Network.transitionSystem)
  · assumption
  · apply Hash.attackerKnows_hash
    apply Concat.attackerKnows_concat
    · apply DiffieHellman'.attackerKnows_dh
      · grind (gen := 50)
      · grind
    · grind
  intro _ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.pure
  · assumption
  grind

set_option trustEvalAsAxioms true in
public
theorem breakDhAndKemAttacker.properties:
  let tr := (breakDhAndKemAttacker.run (Trace.empty)).snd.val
  tr.Reachable transitionSystem ∧
  ∃ t1 xPk yPk zPk k,
    tr.EventLoggedAt (SignedDhKemEvent.clientFinish "Alice" "Bob" xPk yPk zPk k) t1 ∧
    k.AttackerKnows tr
:= by
  intro tr
  refine ⟨ ?_, ?_ ⟩
  · apply Traceful.reachable_of_preservesReachability breakDhAndKemAttacker.preservesReachability
    grind
  suffices
      ∃ t1 t2 xPk yPk zPk k,
        tr.EventLoggedAt (SignedDhKemEvent.clientFinish "Alice" "Bob" xPk yPk zPk k) t1 ∧
        tr.MessageSentAt k t2
  by
    have := Trace.attackerKnows_of_messageSentAt
    grind
  simp only [DY.Trace.eventLoggedAt_iff_eventAt?_eq_some]
  simp only [DY.Trace.messageSentAt_iff_messageSentAt?_eq_some]
  let witness :=
    match (Trace.eventAt? SignedDhKemEvent 16 tr) with
    | some (SignedDhKemEvent.clientFinish _ _ xPk yPk zPk k) => (xPk, yPk, zPk, k)
    | _ => (Comparse.BytesLike.empty, Comparse.BytesLike.empty, Comparse.BytesLike.empty, Comparse.BytesLike.empty)
  refine ⟨ 16, 24, witness.fst, witness.snd.fst, witness.snd.snd.fst, witness.snd.snd.snd, ?_ ⟩
  native_decide

/--
info: 'DY.Example.SignedDHKEM.breakDhAndKemAttacker.properties' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 breakDhAndKemAttacker.properties._native.native_decide.ax_1_7]
-/
#guard_msgs in
#print axioms breakDhAndKemAttacker.properties


public
def breakSigKeyAttacker: Traceful Unit := do
  let (serverVkHandle, pkHandle, _skHandle) ← LongTermKeys.generateKeyPair "SignedDHKEM PKI" "Bob" -- 4
  let serverSkHandle ← Signature'.Broken.breakVk serverVkHandle -- 2
  let sigKey ← Network.receiveMessage serverSkHandle

  let (dhStClientHandle, kemStClientHandle, msgClientHandle) ← Client.initiate "Alice" -- 6

  let msgClientBytes ← Network.receiveMessage msgClientHandle
  let msgClient: ClientMessage ← Comparse.parse msgClientBytes
  let xPk := msgClient.xPk
  let zPk := msgClient.zPk

  let ySk ← Random.attackerGenRand 32
  let yPk := DiffieHellman'.dhPk ySk
  let dhss := DiffieHellman'.dh xPk ySk
  let entropy ← Random.attackerGenRand 32
  let (ct, kemss) := KEM.kemEncap zPk entropy
  let k := Hash.hash (Concat.concat dhss kemss)

  let sigNonce ← Random.attackerGenRand 32
  let sig := Signature'.sign sigKey sigNonce (Comparse.serialize ({xPk, yPk, zPk, ct}: SigInput))
  let msgServerHandle ← Network.sendMessage (Comparse.serialize ({ yPk, ct, sig } : ServerMessage)) -- 1
  let _ ← Client.finish "Alice" "Bob" pkHandle msgServerHandle dhStClientHandle kemStClientHandle -- 2
  let _ ← Network.sendMessage k -- 1
  return ()

#guard (breakSigKeyAttacker.run Trace.empty).fst = some ()

-- Future work: we could design a step-like tactic to automate this proof
theorem breakSigKeyAttacker.preservesReachability
  : breakSigKeyAttacker.PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold Traceful.PreservesReachability
  intro tr h_tr h_pre
  unfold breakSigKeyAttacker

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (LongTermKeys.generateKeyPair.transitionSystem "SignedDHKEM PKI")
  · assumption
  · simp [LongTermKeys.generateKeyPair.transitionSystem]
  intro ⟨ _, pkHandle, skHandle ⟩ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Signature'.Broken.breakVk.transitionSystem)
  · assumption
  · simp [Signature'.Broken.breakVk.transitionSystem]
  intro serverSkHandle tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply Network.receiveMessage.preservesReachability
  · assumption
  · grind
  intro sigKey tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Client.initiate.transitionSystem)
  · assumption
  · simp [Client.initiate.transitionSystem]
  intro ⟨ dhStClientHandle, kemStClientHandle, msgClientHandle ⟩ tr h_post h_tr h_le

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
  intro entropy tr h_post h_tr h_le

  with_reducible apply Traceful.PreservesReachabilityFrom.bind
  · apply Random.attackerGenRand.preservesReachability
  · grind
  · grind
  intro sigNonce tr h_post h_tr h_le

  dsimp only
  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Network.transitionSystem)
  · assumption
  · simp only [Comparse.attackerKnows_serialize, ServerMessage.isWellFormed_eq]
    apply And.intro
    · apply DiffieHellman'.attackerKnows_dhPk
      grind
    apply And.intro
    · apply (fun pk entropy tr h1 h2 => (KEM.attackerKnows_kemEncap pk entropy tr h1 h2).left)
      · grind (ematch := 10)
      grind
    apply Signature'.attackerKnows_sign
    · grind (ematch := 10)
    · grind
    · simp only [Comparse.attackerKnows_serialize, SigInput.isWellFormed_eq]
      apply And.intro
      · grind (ematch := 10)
      apply And.intro
      · apply DiffieHellman'.attackerKnows_dhPk
        grind
      apply And.intro
      · grind (ematch := 10)
      apply (fun pk entropy tr h1 h2 => (KEM.attackerKnows_kemEncap pk entropy tr h1 h2).left)
      · grind (ematch := 10)
      grind
  intro msgServerHandle tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Client.finish.transitionSystem) _ ("Alice", "Bob", pkHandle, msgServerHandle, dhStClientHandle, kemStClientHandle)
  · assumption
  · simp [Client.finish.transitionSystem]
  intro _ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.bind
  · apply TransitionSystem.preservesReachability_step (Network.transitionSystem)
  · assumption
  · apply Hash.attackerKnows_hash
    apply Concat.attackerKnows_concat
    · apply DiffieHellman'.attackerKnows_dh
      · grind (ematch := 10)
      · grind
    · have: msgClient.zPk.AttackerKnows tr := by grind (ematch := 10)
      have := KEM.attackerKnows_kemEncap
      have := Literal.attackerKnows_literalToBytes
      grind
  intro _ tr h_post h_tr h_le

  apply Traceful.PreservesReachabilityFrom.pure
  · assumption
  grind

set_option trustEvalAsAxioms true in
public
theorem breakSigKeyAttacker.properties:
  let tr := (breakSigKeyAttacker.run (Trace.empty)).snd.val
  tr.Reachable transitionSystem ∧
  ∃ t1 xPk yPk zPk k,
    tr.EventLoggedAt (SignedDhKemEvent.clientFinish "Alice" "Bob" xPk yPk zPk k) t1 ∧
    k.AttackerKnows tr
:= by
  intro tr
  refine ⟨ ?_, ?_ ⟩
  · apply Traceful.reachable_of_preservesReachability breakSigKeyAttacker.preservesReachability
    grind
  suffices
    ∃ t1 t2 xPk yPk zPk k,
      tr.EventLoggedAt (SignedDhKemEvent.clientFinish "Alice" "Bob" xPk yPk zPk k) t1 ∧
      tr.MessageSentAt k t2
  by
    have := Trace.attackerKnows_of_messageSentAt
    grind
  simp only [DY.Trace.eventLoggedAt_iff_eventAt?_eq_some]
  simp only [DY.Trace.messageSentAt_iff_messageSentAt?_eq_some]
  let witness :=
    match (Trace.eventAt? SignedDhKemEvent 19 tr) with
    | some (SignedDhKemEvent.clientFinish _ _ xPk yPk zPk k) => (xPk, yPk, zPk, k)
    | _ => (Comparse.BytesLike.empty, Comparse.BytesLike.empty, Comparse.BytesLike.empty, Comparse.BytesLike.empty)
  refine ⟨ 19, 21, witness.fst, witness.snd.fst, witness.snd.snd.fst, witness.snd.snd.snd, ?_ ⟩
  native_decide

/--
info: 'DY.Example.SignedDHKEM.breakSigKeyAttacker.properties' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 breakSigKeyAttacker.properties._native.native_decide.ax_1_7]
-/
#guard_msgs in
#print axioms breakSigKeyAttacker.properties

end DY.Example.SignedDHKEM
