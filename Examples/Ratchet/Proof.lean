module

import DY.Meta
public import Examples.Ratchet.Specification
import all Examples.Ratchet.Specification

namespace DY.Example.Ratchet

open DY.Comparse

-- Future work: the following section is boilerplate that could be meta-programmed
public section ProofTraceConfig

class HasProofTrace extends HasExecTrace where
  [traceProof: ProofTrace.Def]
  [traceProof0: ProofTrace.Has Network.TracePart.Proof]
  [traceProof1: ProofTrace.Has Random.TracePart.Proof]
  [traceProof2: ProofTrace.Has (ProtocolEvent.TracePart.Proof RatchetEvent)]
  [traceProof3: ProofTrace.Has (PersistentLocalState.CompromisableState.TracePart.Proof StateMyTurn)]
  [traceProof4: ProofTrace.Has (PersistentLocalState.CompromisableState.TracePart.Proof StateOtherTurn)]
  [traceProof5: ProofTrace.Has (LongTermKeys.TracePart.Proof "Ratchet PKI")]

attribute [reducible, scoped instance] HasProofTrace.traceProof
attribute [reducible, scoped instance] HasProofTrace.traceProof0
attribute [reducible, scoped instance] HasProofTrace.traceProof1
attribute [reducible, scoped instance] HasProofTrace.traceProof2
attribute [reducible, scoped instance] HasProofTrace.traceProof3
attribute [reducible, scoped instance] HasProofTrace.traceProof4
attribute [reducible, scoped instance] HasProofTrace.traceProof5

end ProofTraceConfig

public section BytesInvariants

variable [HasProofTrace]

def transcriptToHash (transcript: Transcript): Bytes :=
  transcript.foldr (fun elem txhash => computeTranscriptHash txhash elem) initialTranscriptHash

theorem initialTranscriptHash_ne_computeTranscriptHash
  (previousTxHash: Bytes) (elem: TranscriptElement)
  : initialTranscriptHash ≠ computeTranscriptHash previousTxHash elem
:= by
  have: initialTranscriptHash.length = 0 := by
    simp [initialTranscriptHash, Comparse.BytesLike.empty]
  have: (computeTranscriptHash previousTxHash elem).length ≠ 0 := by
    simp [computeTranscriptHash]
  grind

theorem computeTranscriptHash_inj
  (previousTxHash1: Bytes) (elem1: TranscriptElement)
  (previousTxHash2: Bytes) (elem2: TranscriptElement)
  : computeTranscriptHash previousTxHash1 elem1 = computeTranscriptHash previousTxHash2 elem2 →
    (previousTxHash1 = previousTxHash2 ∧ elem1 = elem2)
:= by
  simp only [computeTranscriptHash]
  grind [Hash.hash_inj]

@[grind inj]
theorem transcriptToHash_injective
  : Function.Injective transcriptToHash
:= by
  unfold Function.Injective
  intro transcript1 transcript2
  induction transcript1 generalizing transcript2
  · cases transcript2 <;>
    simp [transcriptToHash, initialTranscriptHash_ne_computeTranscriptHash]
  cases transcript2
  · simp [transcriptToHash]
    grind [initialTranscriptHash_ne_computeTranscriptHash]
  simp_all only [transcriptToHash, List.foldr_cons, List.cons.injEq]
  grind [computeTranscriptHash_inj]

def stateLabel
  (me: Participant) (transcript: Transcript)
  : Label
where
  IsCorrupt tr := StateCompromised me transcript tr

def stateTxHashLabel
  (txHash: Bytes)
  : Label
where
  IsCorrupt tr :=
    ∃ transcript,
      transcriptToHash transcript = txHash ∧
      match transcript with
      | e1::e2::_ =>
        StateCompromised e1.recipient transcript tr ∨ StateCompromised e2.recipient transcript tr
      | _ => True
  isCorrupt_mono tr1 tr2 _ := by
    intro _ -- grind bug?
    grind

theorem stateTxHashLabel_eq
  (transcript: Transcript)
  (h: 2 ≤ transcript.length)
  : stateTxHashLabel (transcriptToHash transcript) =
      (stateLabel transcript[0].recipient transcript).join (stateLabel transcript[1].recipient transcript)
:= by
  ext
  simp [stateTxHashLabel, stateLabel]
  grind [cases List]

instance: KdfExpand.KdfExpandInvariant where
  usage prkUsage info := Usage.nothing
  label prkUsage prkLabel info :=
    prkLabel.join (stateTxHashLabel info)

mutual
def IsKeyMyTurn (l: Transcript) (k: Bytes): Prop :=
  match l with
  | [] | [_] => k = firstKey
  | e1::e2::rest =>
    ∃ kPrev dhSk,
      IsKeyOtherTurn (e2::rest) kPrev ∧
      DiffieHellman.dhPk dhSk = e2.dhPk ∧
      k = KdfExpand.kdfExpand (KdfExtract.kdfExtract (DiffieHellman.dh e1.dhPk dhSk) kPrev) (transcriptToHash l) 32

def IsKeyOtherTurn (l: Transcript) (k: Bytes): Prop :=
  match l with
  | [] | [_] => k = firstKey
  | e1::e2::rest =>
    ∃ kPrev dhSk,
      IsKeyMyTurn (e2::rest) kPrev ∧
      DiffieHellman.dhPk dhSk = e1.dhPk ∧
      k = KdfExpand.kdfExpand (KdfExtract.kdfExtract (DiffieHellman.dh e2.dhPk dhSk) kPrev) (transcriptToHash l) 32
end

theorem isKeyMyTurn_isKeyOtherTurn
  (l: Transcript) (k1 k2: Bytes)
  : IsKeyMyTurn l k1 →
    IsKeyOtherTurn l k2 →
    k1 = k2
:= by
  induction l generalizing k1 k2
  · simp [IsKeyMyTurn, IsKeyOtherTurn]; grind
  rename_i e1 e2rest _
  cases e2rest
  · simp [IsKeyMyTurn, IsKeyOtherTurn]; grind
  rename_i e2 rest _
  conv => lhs; unfold IsKeyMyTurn
  conv => rhs; lhs; unfold IsKeyOtherTurn
  grind

def labelBeforeTimestamp (l: Label) (i: Nat): Label where
  IsCorrupt tr := l.IsCorrupt (tr.prefix i)

def labelBeforeEvent (l: Label) (me other: Participant) (transcript: Transcript): Label where
  IsCorrupt tr :=
    ∃ trBefore,
      trBefore ≤ tr ∧
      l.IsCorrupt trBefore ∧
      (¬ (∃ k, trBefore.EventLogged (RatchetEvent.receiveUpdate me other transcript k)))
  isCorrupt_mono := by grind [Trace.le_trans]

theorem labelBeforeEvent_canFlow_labelBeforeTimestamp
  (l: Label) (me other: Participant) (transcript: Transcript)
  (i: Nat)
  (tr: ExecTrace)
  : i ≤ tr.length →
    (∃ k, (tr.prefix i).EventLogged (RatchetEvent.receiveUpdate me other transcript k)) →
    (∀ i', i' < i → ¬ ∃ k, (tr.prefix i').EventLogged (RatchetEvent.receiveUpdate me other transcript k)) →
    (labelBeforeEvent l me other transcript).CanFlow (labelBeforeTimestamp l (i-1)) tr
:= by
  simp only [Label.CanFlow, labelBeforeEvent, labelBeforeTimestamp]
  intro h1 h2 h3
  intro trLater h_le h
  exists tr.prefix (i-1)
  apply And.intro; grind [Trace.le_trans]
  apply And.intro
  · grind
  grind

noncomputable
def findMinAux (p: Nat → Prop) (i1 i2: Nat): Nat := by
  by_cases i1 ≥ i2 ∨ p i1
  · exact i1
  · exact findMinAux p (i1+1) i2
termination_by i2-i1

omit [HasProofTrace] in
theorem findMinAux_correct
  (p: Nat → Prop) (i1 i2: Nat)
  : (∀ i, i < i1 → ¬ p i) →
    p i2 →
    p (findMinAux p i1 i2) ∧
    (∀ i, i < (findMinAux p i1 i2) → ¬ p i)
:= by
  fun_induction findMinAux <;> grind

omit [HasProofTrace] in
theorem exists_minimal
  (p: Nat → Prop) (i: Nat) (h: p i)
  : ∃ min, p min ∧ ∀ i', i' < min → ¬ p i'
:=
  ⟨ findMinAux p 0 i, findMinAux_correct p 0 i (by grind) h ⟩

theorem Trace.exists_first_eventLoggedAt
  {EventT: Type} [ExecTrace.Has (ProtocolEvent.TracePart.Exec EventT)]
  (pred: EventT → Prop)
  (tr: ExecTrace)
  : (∃ ev, pred ev ∧ tr.EventLogged ev) →
    ∃ i ev',
      pred ev' ∧
      tr.EventLoggedAt ev' i ∧
      (tr.prefix (i+1)).EventLogged ev' ∧
      (∀ i' ev'', i' ≤ i → pred ev'' → ¬ (tr.prefix i').EventLogged ev'')
:= by
  intro _
  have ⟨ i, h_logged_before_i, h_not_logged ⟩ := exists_minimal (fun i => ∃ ev, pred ev ∧ (tr.prefix i).EventLogged ev) tr.length (by grind)
  have ⟨ ev', h_pred, i', h_logged ⟩ := h_logged_before_i
  by_cases i' = i-1
  · grind
  exfalso
  have := h_not_logged (i'+1) (by grind)
  simp only [Trace.EventLogged, not_exists, not_and] at this
  apply this ev' h_pred i'
  have := DY.Trace.eventLoggedAt_of_le_of_lt_length ev' i' (tr.prefix (i'+1)) (tr.prefix i) (by grind) (by grind)
  grind

def ltkLabel (p: Participant): Label where
  IsCorrupt tr := ∃ spk, LongTermKeys.LongTermKeyCompromised "Ratchet PKI" p spk tr

mutual
def keyLabelMyTurn (me other: Participant) (transcript: Transcript): Label :=
  match transcript with
  | [] | [_] => Label.pub
  | _::transcriptTail =>
    (((stateLabel me transcript).join (stateLabel other transcript)).join (
      (keyLabelOtherTurn me other transcriptTail).meet (
        (stateLabel me transcriptTail).join (
          (stateLabel other transcript).join (labelBeforeEvent (ltkLabel other) me other transcript)
        )
      )
    ))

def keyLabelOtherTurn (me other: Participant) (transcript: Transcript): Label :=
  match transcript with
  | [] | [_] => Label.pub
  | _::transcriptTail =>
    (((stateLabel me transcript).join (stateLabel other transcript)).join (
      (keyLabelMyTurn me other transcriptTail).meet (
        (stateLabel me transcript).join (
          (stateLabel other transcriptTail).join (labelBeforeEvent (ltkLabel other) me other transcriptTail)
        )
      )
    ))
end

theorem keyLabelMyTurn_shortTranscript
  (me other: Participant) (transcript: Transcript)
  : transcript.length ≤ 1 →
    keyLabelMyTurn me other transcript = Label.pub
:= by
  unfold keyLabelMyTurn
  grind [cases List]

theorem keyLabelOtherTurn_shortTranscript
  (me other: Participant) (transcript: Transcript)
  : transcript.length ≤ 1 →
    keyLabelOtherTurn me other transcript = Label.pub
:= by
  unfold keyLabelOtherTurn
  grind [cases List]

theorem keyLabelMyTurn_eq
  (me other: Participant) (transcript: Transcript)
  : 2 ≤ transcript.length →
    keyLabelMyTurn me other transcript =
    (((stateLabel me transcript).join (stateLabel other transcript)).join (
      (keyLabelOtherTurn me other transcript.tail).meet (
        (stateLabel me transcript.tail).join (
          (stateLabel other transcript).join (labelBeforeEvent (ltkLabel other) me other transcript)
        )
      )
    ))
:= by
  unfold keyLabelMyTurn
  grind

theorem keyLabelOtherTurn_eq
  (me other: Participant) (transcript: Transcript)
  : 2 ≤ transcript.length →
    keyLabelOtherTurn me other transcript =
    (((stateLabel me transcript).join (stateLabel other transcript)).join (
      (keyLabelMyTurn me other transcript.tail).meet (
        (stateLabel me transcript).join (
          (stateLabel other transcript.tail).join (labelBeforeEvent (ltkLabel other) me other transcript.tail)
        )
      )
    ))
:= by
  unfold keyLabelOtherTurn
  grind

structure LongTermKeyUsage where
  principal: Participant

instance : ParseableSerializable LongTermKeyUsage := .mk <|
  .triviallyIsomorphic
    (.string)
    (fun principal => { principal })
    (fun { principal := principal } => principal)

@[grind]
def mkLongTermKeyUsage (me: Participant): Usage := {
  type := "SigKey",
  tag := "Ratchet PKI",
  data := serialize ({ principal := me }: LongTermKeyUsage)
}

@[grind inj]
theorem mkLongTermKeyUsage_injective:
  Function.Injective mkLongTermKeyUsage
  := by
    simp [Function.Injective, mkLongTermKeyUsage]
    grind

instance RatchetSignPred
  : Signature.SignPred
where
  Pred skUsg _ msg tr :=
    ∃ signer, skUsg = mkLongTermKeyUsage signer ∧ (
      match parse msg with
      | none => False
      | some (msg: SigInput) =>
        ∃ transcript,
          transcriptToHash transcript = msg.transcriptHash ∧
          (∃ k h,
            IsKeyOtherTurn transcript k ∧
            tr.erase.EventLogged (RatchetEvent.sendUpdate signer (transcript.head h).recipient transcript k)
          ) ∧
          (∃ dhSk h, -- work around dhSkLabel :|
            dhSk.WellFormed tr ∧ -- TODO could be removed?
            DiffieHellman.dhPk dhSk = (transcript.head h).dhPk ∧
            dhSk.label tr = stateLabel signer transcript
          )
    )

instance
  [Bytes.Invariants.Def]
  [Bytes.Invariants.Has DiffieHellman.DhPk.BytesPart.invariants]
  [Bytes.Invariants.Has Literal.BytesPart.invariants]
  [Bytes.Invariants.Has Concat.BytesPart.invariants]
  : Signature.SignPred.Lawful
where
  pred_mono := by
    intro _ _ _ _ _ _ _ _ _ _ _
    intro ⟨ server, h ⟩
    exists server
    grind [DiffieHellman.dhPk.wellFormed]

end BytesInvariants

-- Future work: the following section is boilerplate that could be meta-programmed
public section BytesInvariantsConfig

class HasBytesInvariants extends HasProofTrace where
  [bytesInv: Bytes.Invariants.Def]
  [bytesInvProof: Bytes.Invariants.Lawful]
  [bytesInv0: Bytes.Invariants.Has Random.BytesPart.invariants]
  [bytesInv1: Bytes.Invariants.Has Literal.BytesPart.invariants]
  [bytesInv2: Bytes.Invariants.Has Concat.BytesPart.invariants]
  [bytesInv3: Bytes.Invariants.Has Hash.BytesPart.invariants]
  [bytesInv4: Bytes.Invariants.Has Signature.BytesPart.invariants]
  [bytesInv5: Bytes.Invariants.Has DiffieHellman.BytesPart.invariants]
  [bytesInv6: Bytes.Invariants.Has KdfExtract.BytesPart.invariants]
  [bytesInv7: Bytes.Invariants.Has KdfExpand.BytesPart.invariants]

attribute [reducible, scoped instance] HasBytesInvariants.bytesInv
attribute [           scoped instance] HasBytesInvariants.bytesInvProof
attribute [           scoped instance] HasBytesInvariants.bytesInv0
attribute [           scoped instance] HasBytesInvariants.bytesInv1
attribute [           scoped instance] HasBytesInvariants.bytesInv2
attribute [           scoped instance] HasBytesInvariants.bytesInv3
attribute [           scoped instance] HasBytesInvariants.bytesInv4
attribute [           scoped instance] HasBytesInvariants.bytesInv5
attribute [           scoped instance] HasBytesInvariants.bytesInv6
attribute [           scoped instance] HasBytesInvariants.bytesInv7

end BytesInvariantsConfig

public section TraceInvariant

variable [HasBytesInvariants]

instance StateMyTurn.Invariant : PersistentLocalState.CompromisableLocalStateInv StateMyTurn
where
  Invariant me st tr :=
    let { transcript, recipient, transcriptHash, otherDhPk, k } := st
    transcriptHash = transcriptToHash transcript ∧
    transcriptHash.Publishable tr ∧
    (∀ elem ∈ transcript, elem.dhPk.Publishable tr) ∧
    (∃ h, (transcript.head h).recipient = me) ∧
    (∃ h, (transcript.head h).dhPk = otherDhPk) ∧
    IsKeyMyTurn transcript k ∧
    otherDhPk.Publishable tr ∧
    ((stateLabel recipient transcript).join ((labelBeforeEvent (ltkLabel recipient) me recipient transcript))).CanFlow (otherDhPk.dhSkLabel tr) tr.erase ∧
    k.Invariant tr ∧
    (k.label tr).CanFlow (stateLabel me transcript) tr.erase ∧
    (keyLabelMyTurn me recipient transcript).CanFlow (k.label tr) tr.erase ∧
    (tr.erase.EventLogged (RatchetEvent.receiveUpdate me recipient transcript k))
  invariant_mono := by grind
  knowableBy_of_invariant me st tr := by
    have: (stateLabel me st.transcript).CanFlow (PersistentLocalState.label me st) tr.erase := by
      cases st
      simp [Label.CanFlow, stateLabel, StateCompromised]
      grind
    grind [Label.canFlow_trans]

-- for monotonicity
theorem StateMyTurn.invariant_of_localStateInv
  (participant: Participant) (st: StateMyTurn)
  : PersistentLocalState.LocalStateInv.Invariant participant st tr → (
      st.otherDhPk.Invariant tr ∧
      st.k.Invariant tr
    )
:= by
  simp [PersistentLocalState.LocalStateInv.Invariant]
  grind

grind_pattern [grind_mono] StateMyTurn.invariant_of_localStateInv => PersistentLocalState.LocalStateInv.Invariant participant st tr

instance StateOtherTurn.Invariant : PersistentLocalState.CompromisableLocalStateInv StateOtherTurn
where
  Invariant me st tr :=
    let { transcript, recipient, transcriptHash, myDhSk, k } := st
    transcriptHash = transcriptToHash transcript ∧
    transcriptHash.Publishable tr ∧
    (∀ elem ∈ transcript, elem.dhPk.Publishable tr) ∧
    (∃ h, (transcript.head h).recipient = recipient) ∧
    (∃ h, (transcript.head h).dhPk = DiffieHellman.dhPk myDhSk) ∧
    IsKeyOtherTurn transcript k ∧
    myDhSk.Invariant tr ∧
    myDhSk.label tr = stateLabel me transcript ∧
    k.Invariant tr ∧
    (k.label tr).CanFlow (stateLabel me transcript) tr.erase ∧
    (keyLabelOtherTurn me recipient transcript).CanFlow (k.label tr) tr.erase ∧
    (tr.erase.EventLogged (RatchetEvent.sendUpdate me recipient transcript k))
  invariant_mono := by grind
  knowableBy_of_invariant me st tr := by
    have: (stateLabel me st.transcript).CanFlow (PersistentLocalState.label me st) tr.erase := by
      cases st
      simp [Label.CanFlow, stateLabel, StateCompromised]
      grind
    grind [Label.canFlow_trans]

-- for monotonicity
theorem StateOtherTurn.invariant_of_localStateInv
  (participant: Participant) (st: StateOtherTurn)
  : PersistentLocalState.LocalStateInv.Invariant participant st tr → (
      st.myDhSk.Invariant tr ∧
      st.k.Invariant tr
    )
:= by
  simp [PersistentLocalState.LocalStateInv.Invariant]
  grind

grind_pattern [grind_mono] StateOtherTurn.invariant_of_localStateInv => PersistentLocalState.LocalStateInv.Invariant participant st tr

@[grind]
instance : LongTermKeys.ProofConfig "Ratchet PKI" mkLongTermKeyUsage (LongTermKeys.label "Ratchet PKI")
where
  IsLongTermPublicKey who vk tr :=
    vk.Publishable tr ∧
    vk.signKeyLabel tr = LongTermKeys.label "Ratchet PKI" who vk ∧
    vk.SignKeyHasUsage (mkLongTermKeyUsage who) tr

  isLongTermPublicKey_of_invariant := by
    simp_all [Bytes.Publishable]
    grind

instance RatchetEventInv : ProtocolEvent.EventInv (RatchetEvent)
where
  Invariant tr ev :=
    match ev with
    | .sendUpdate me other transcript k =>
      (2 ≤ transcript.length → ∃ k', tr.erase.EventLogged (RatchetEvent.receiveUpdate me other transcript.tail k')) ∧
      k.Invariant tr ∧
      (keyLabelOtherTurn me other transcript).CanFlow (k.label tr) tr.erase
    | .receiveUpdate me other transcript k =>
      (2 ≤ transcript.length → ∃ k', tr.erase.EventLogged (RatchetEvent.sendUpdate me other transcript.tail k')) ∧
      k.Invariant tr ∧
      (∃ h,
        (transcript.head h).dhPk.Invariant tr ∧
        ((stateLabel other transcript).join (labelBeforeTimestamp (ltkLabel other) tr.length)).CanFlow ((transcript.head h).dhPk.dhSkLabel tr) tr.erase
      ) ∧
      ( ∀ h: 2 ≤ transcript.length,
        (((stateLabel me transcript).join (stateLabel other transcript)).join (
          (keyLabelOtherTurn me other transcript.tail).meet (
            (stateLabel me transcript.tail).join (
            ((transcript.head (by grind)).dhPk.dhSkLabel tr)
            )
          )
        )).CanFlow (k.label tr) tr.erase
       ) ∧
      (
        tr.erase.EventLogged (RatchetEvent.sendUpdate other me transcript k) ∨
        (∃ spk, LongTermKeys.LongTermKeyCompromised "Ratchet PKI" other spk tr.erase)
      )

end TraceInvariant

-- Future work: the following section is boilerplate that could be meta-programmed
public section TraceInvariantConfig

class HasTraceInvariant extends HasBytesInvariants where
  [traceInv: Trace.Invariant.Def]
  [traceInv0: Trace.Invariant.Has Network.TracePart.Proof]
  [traceInv1: Trace.Invariant.Has Random.TracePart.Proof]
  [traceInv2: Trace.Invariant.Has (ProtocolEvent.TracePart.Proof RatchetEvent)]
  [traceInv3: Trace.Invariant.Has (PersistentLocalState.CompromisableState.TracePart.Proof StateMyTurn)]
  [traceInv4: Trace.Invariant.Has (PersistentLocalState.CompromisableState.TracePart.Proof StateOtherTurn)]
  [traceInv5: Trace.Invariant.Has (LongTermKeys.TracePart.Proof "Ratchet PKI")]
  [attBaseThm: Trace.publishable_of_baseAttackerKnows.Proof]
  [attThm: Bytes.publishable_of_attackerKnows.Proof]

attribute [reducible, scoped instance] HasTraceInvariant.traceInv
attribute [           scoped instance] HasTraceInvariant.traceInv0
attribute [           scoped instance] HasTraceInvariant.traceInv1
attribute [           scoped instance] HasTraceInvariant.traceInv2
attribute [           scoped instance] HasTraceInvariant.traceInv3
attribute [           scoped instance] HasTraceInvariant.traceInv4
attribute [           scoped instance] HasTraceInvariant.traceInv5
attribute [           scoped instance] HasTraceInvariant.attBaseThm
attribute [           scoped instance] HasTraceInvariant.attThm

end TraceInvariantConfig

public section Proofs

variable [HasTraceInvariant]

attribute [local grind] LongTermKeys.IsLongTermPublicKey
attribute [local grind] LongTermKeys.IsLongTermSecretKey

@[instance]
theorem initialTranscriptHash.proof
  : HoareTriplePure
    (initialTranscriptHash)
    (fun _ => True)
    (fun res tr => res.Publishable tr)
:= by
  apply HoareTriplePure.mk
  intro tr _
  unfold initialTranscriptHash
  -- TODO from here it should be simply `grind`
  simp [Comparse.BytesLike.empty]
  simp [Bytes.Publishable]
  grind

@[instance]
theorem computeTranscriptHash.proof
  (previousTranscriptHash: Bytes) (elem: TranscriptElement)
  : HoareTriplePure
      (computeTranscriptHash previousTranscriptHash elem)
      (fun tr =>
        previousTranscriptHash.Publishable tr ∧
        elem.dhPk.Publishable tr
      )
      (fun res tr =>
        res.Publishable tr
      )
:= by
  apply HoareTriplePure.mk
  intro tr _
  unfold computeTranscriptHash
  lift_lets; intro input
  have: (serialize input).Publishable tr := by grind
  grind [Hash.hash.invariant, Hash.hash.label]

@[instance]
theorem firstKey.proof
  : HoareTriplePure
    (firstKey)
    (fun _ => True)
    (fun res tr => res.Publishable tr)
:= by
  apply HoareTriplePure.mk
  intro tr _
  unfold firstKey
  -- TODO from here it should be simply `grind`
  simp [Bytes.Publishable]
  grind

@[instance]
theorem initiate.proof (me other: Participant) (mySigKeyHandle: Nat)
  : HoareTriple
    (initiate me other mySigKeyHandle)
    (fun _ => True)
    (fun _ _ => True)
:= by
  unfold initiate
  step with ⟨ fun dhSk => stateLabel me [{ recipient := other, dhPk := (DiffieHellman.dhPk dhSk)}], Usage.nothing ⟩
  step
  step_intro
  step_intro
  hoist
  step
  step
  step
  step with ⟨ fun _ => Label.secret, Usage.nothing ⟩
  step_intro
  step
  step_intro
  step by
    simp only [ProtocolEvent.EventInv.Invariant]
    grind [keyLabelOtherTurn_shortTranscript]
  step by
    simp only [PersistentLocalState.LocalStateInv.Invariant]
    unfold transcriptToHash IsKeyOtherTurn
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; grind [Label.canFlow_trans]
    grind [keyLabelOtherTurn_shortTranscript]
  step_let sig with ⟨ mkLongTermKeyUsage me ⟩ by
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; grind
    left
    apply And.intro; grind
    simp only [Signature.SignPred.Pred]
    exists me
    unfold transcriptToHash IsKeyOtherTurn
    simp only [parse_serialize, true_and]
    exists transcript
    grind
  step by
    have: (serialize ({ transcriptHash := transcriptHash }: SigInput)).Publishable tr := by grind
    grind
  step
  grind

@[instance]
theorem processInitiate.proof (me other: Participant) (otherVerifKeyHandle: Nat) (msgHandle: Nat)
  : HoareTriple
    (processInitiate me other otherVerifKeyHandle msgHandle)
    (fun _ => True)
    (fun _ _ => True)
:= by
  unfold processInitiate
  step
  step
  step_intro
  step_intro
  hoist
  step
  step
  step
  step with ⟨ mkLongTermKeyUsage other ⟩
  step
  step by
    simp only [ProtocolEvent.EventInv.Invariant]
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro
    · have: transcriptToHash transcript = transcriptHash := by grind [transcriptToHash]
      simp_all [Signature.SignPred.Pred, LongTermKeys.IsLongTermPublicKey]
      have : msg.dhPk.dhSkLabel tr = stateLabel other transcript ∨ (LongTermKeys.label "Ratchet PKI" other verifKey).CanFlow Label.pub tr.erase := by grind
      simp_all [Label.CanFlow, labelBeforeTimestamp, ltkLabel, LongTermKeys.label]
      have: tr.erase.length = tr.length := by grind
      grind
    apply And.intro; grind
    simp_all [Signature.SignPred.Pred, LongTermKeys.IsLongTermPublicKey, LongTermKeys.label]
    have: IsKeyMyTurn transcript k := by unfold IsKeyMyTurn; grind
    have := fun k' => isKeyMyTurn_isKeyOtherTurn transcript k k'
    have : transcriptToHash transcript = transcriptHash := by unfold transcriptToHash; grind
    grind
  step_intro
  step by
    simp only [PersistentLocalState.LocalStateInv.Invariant]
    apply And.intro; unfold transcriptToHash; grind
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; unfold IsKeyMyTurn; grind
    apply And.intro; grind
    have: ((stateLabel st.recipient st.transcript).join (labelBeforeEvent (ltkLabel st.recipient) me st.recipient st.transcript)).CanFlow (msg.dhPk.dhSkLabel tr) tr.erase := by
      have ⟨ i, ev, ⟨ k', h_ev ⟩, _ ⟩ := Trace.exists_first_eventLoggedAt (fun ev => ∃ k, ev = (RatchetEvent.receiveUpdate me st.recipient transcript k)) tr.erase (by grind)
      have := labelBeforeEvent_canFlow_labelBeforeTimestamp (ltkLabel st.recipient) me st.recipient transcript (i+1) tr.erase (by grind) (by grind) (by grind)
      have := Trace.eventInv_of_eventLoggedAt (RatchetEvent.receiveUpdate me st.recipient transcript k') (i) tr (by grind) (by grind)
      simp only [ProtocolEvent.EventInv.Invariant] at this
      simp_all [Label.CanFlow]
      grind [Trace.le_trans]
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; grind [Label.canFlow_trans]
    apply And.intro; grind [keyLabelMyTurn_shortTranscript]
    grind
  grind

@[instance]
theorem sendUpdate.proof (me: Participant) (mySigKeyHandle: Nat) (stHandle: Nat)
  : HoareTriple
    (sendUpdate me mySigKeyHandle stHandle)
    (fun _ => True)
    (fun _ _ => True)
:= by
  unfold sendUpdate
  step
  step with ⟨ fun dhSk => stateLabel me ({ recipient := st.recipient, dhPk := (DiffieHellman.dhPk dhSk)}::st.transcript), Usage.nothing ⟩
  step
  step_intro
  step_intro
  step by
    simp_all [PersistentLocalState.LocalStateInv.Invariant]
    grind
  have: transcriptToHash transcript = transcriptHash := by simp_all only [PersistentLocalState.LocalStateInv.Invariant, transcriptToHash]; grind
  step
  step with ⟨ fun _ => Label.secret, Usage.nothing ⟩
  step_intro
  step by
    simp_all only [PersistentLocalState.LocalStateInv.Invariant]
    grind
  hoist
  step by
    have: st.k.Invariant tr := by simp_all only [PersistentLocalState.LocalStateInv.Invariant]
    grind
  step_intro
  step with ⟨ k_prk.usage tr ⟩ by simp [Bytes.HasUsage]; grind
  have: IsKeyOtherTurn transcript k := by unfold IsKeyOtherTurn; simp_all [PersistentLocalState.LocalStateInv.Invariant]; grind
  have: (keyLabelOtherTurn me st.recipient transcript).CanFlow (k.label tr) tr.erase := by
    have: ((k_prk.label tr).join (stateTxHashLabel transcriptHash)).CanFlow (k.label tr) tr.erase := by
      simp_all [KdfExpand.KdfExpandInvariant.label]
    have: stateTxHashLabel transcriptHash = (stateLabel me transcript).join (stateLabel st.recipient transcript) := by
      simp_all [PersistentLocalState.LocalStateInv.Invariant]
      have := stateTxHashLabel_eq transcript
      grind
    have: ((dhss.label tr).meet (keyLabelMyTurn me st.recipient (transcript.tail))).CanFlow (k_prk.label tr) tr.erase := by
      simp_all [PersistentLocalState.LocalStateInv.Invariant]
      grind [Label.canFlow_trans]
    have: (stateLabel me transcript).CanFlow (dhSk.label tr) tr.erase := by grind
    have: ((stateLabel st.recipient transcript.tail).join ((labelBeforeEvent (ltkLabel st.recipient) me st.recipient transcript.tail))).CanFlow (st.otherDhPk.dhSkLabel tr) tr.erase := by
      simp_all [PersistentLocalState.LocalStateInv.Invariant]
      grind
    have: 2 ≤ transcript.length := by simp_all only [PersistentLocalState.LocalStateInv.Invariant]; grind
    have := keyLabelOtherTurn_eq me st.recipient transcript (by grind)
    simp_all [Label.CanFlow]
    have: tr.erase.length = tr.length := by grind
    grind [Trace.le_trans]
  step by
    simp only [ProtocolEvent.EventInv.Invariant]
    simp_all [PersistentLocalState.LocalStateInv.Invariant]
    grind
  step_intro
  step by
    subst st
    simp only [PersistentLocalState.LocalStateInv.Invariant]
    apply And.intro; simp_all [PersistentLocalState.LocalStateInv.Invariant, transcriptToHash]
    apply And.intro; grind
    apply And.intro; simp_all [PersistentLocalState.LocalStateInv.Invariant]; grind
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro
    · have: (k.label tr).CanFlow (stateTxHashLabel transcriptHash) tr.erase := by simp_all only [KdfExpand.KdfExpandInvariant.label]; grind [Label.canFlow_trans]
      simp_all [PersistentLocalState.LocalStateInv.Invariant]
      have := stateTxHashLabel_eq transcript
      grind
    apply And.intro; grind
    grind
  step_let sig with ⟨ mkLongTermKeyUsage me ⟩ by
    simp [Signature.SignPred.Pred]
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; grind
    left
    apply And.intro; grind
    exists me
    apply And.intro; grind
    exists transcript
    apply And.intro; grind
    apply And.intro; grind
    grind
  step by
    have: (serialize ({ transcriptHash := transcriptHash }: SigInput)).Publishable tr := by grind
    grind
  step
  grind

theorem eventLogged_receiveUpdate_dhPk_label
  (me recipient: Participant) (transcript: Transcript) (k: Bytes)
  (tr: ProofTrace)
  (h_transcript: 2 ≤ transcript.length)
  : tr.Invariant →
    tr.erase.EventLogged (RatchetEvent.receiveUpdate me recipient transcript k) →
    ((stateLabel recipient transcript).join (labelBeforeEvent (ltkLabel recipient) me recipient transcript)).CanFlow ((transcript.head (by grind)).dhPk.dhSkLabel tr) tr.erase
:= by
  intro _ _ _
  have ⟨ i, ev, ⟨ k', h_ev ⟩, _ ⟩ := Trace.exists_first_eventLoggedAt (fun ev => ∃ k, ev = (RatchetEvent.receiveUpdate me recipient transcript k)) tr.erase (by grind)
  have := labelBeforeEvent_canFlow_labelBeforeTimestamp (ltkLabel recipient) me recipient transcript (i+1) tr.erase (by grind) (by grind) (by grind)
  have := Trace.eventInv_of_eventLoggedAt (RatchetEvent.receiveUpdate me recipient transcript k') (i) tr (by grind) (by grind)
  simp only [ProtocolEvent.EventInv.Invariant] at this
  simp_all [Label.CanFlow]
  grind [Trace.le_trans]

theorem eventLogged_receiveUpdate_key_label
  (me recipient: Participant) (transcript: Transcript) (k: Bytes)
  (tr: ProofTrace)
  : 2 ≤ transcript.length →
    tr.Invariant →
    tr.erase.EventLogged (RatchetEvent.receiveUpdate me recipient transcript k) →
    (keyLabelMyTurn me recipient transcript).CanFlow (k.label tr) tr.erase
:= by
  intro _ _ _
  have := eventLogged_receiveUpdate_dhPk_label me recipient transcript k tr
  have := keyLabelMyTurn_eq me recipient transcript (by grind)
  have := Trace.eventInv_of_eventLogged (RatchetEvent.receiveUpdate me recipient transcript k) tr (by grind) (by grind)
  simp only [ProtocolEvent.EventInv.Invariant] at this
  simp_all [Label.CanFlow]
  have: tr.erase.length = tr.length := by grind
  grind [Trace.le_trans]

@[instance]
theorem processUpdate.proof (me: Participant) (otherVerifKeyHandle: Nat) (stHandle msgHandle: Nat)
  : HoareTriple
    (processUpdate me otherVerifKeyHandle stHandle msgHandle)
    (fun _ => True)
    (fun _ _ => True)
:= by
  unfold processUpdate
  step
  step
  step
  step_intro
  step_intro
  step by
    simp_all [PersistentLocalState.LocalStateInv.Invariant]
    grind
  have: transcriptToHash transcript = transcriptHash := by simp_all only [PersistentLocalState.LocalStateInv.Invariant, transcriptToHash]; grind
  step
  step with ⟨ mkLongTermKeyUsage st.recipient ⟩
  step by simp_all [PersistentLocalState.LocalStateInv.Invariant]; grind
  hoist
  step by simp_all [PersistentLocalState.LocalStateInv.Invariant]
  step_intro
  step with ⟨ k_prk.usage tr ⟩ by simp_all [PersistentLocalState.LocalStateInv.Invariant, Bytes.HasUsage]
  have: IsKeyMyTurn transcript k := by unfold IsKeyMyTurn; simp_all [PersistentLocalState.LocalStateInv.Invariant]; grind
  step by
    simp only [ProtocolEvent.EventInv.Invariant]
    apply And.intro
    · simp_all [PersistentLocalState.LocalStateInv.Invariant, Bytes.HasUsage]
      grind
    apply And.intro; grind
    apply And.intro
    · simp_all [PersistentLocalState.LocalStateInv.Invariant]
      simp_all [Signature.SignPred.Pred, LongTermKeys.IsLongTermPublicKey]
      have : msg.dhPk.dhSkLabel tr = stateLabel st.recipient transcript ∨ (LongTermKeys.label "Ratchet PKI" st.recipient verifKey).CanFlow Label.pub tr.erase := by grind
      simp_all [Label.CanFlow, labelBeforeTimestamp, ltkLabel, LongTermKeys.label]
      have: tr.erase.length = tr.length := by grind
      grind
    apply And.intro
    · have: ((k_prk.label tr).join (stateTxHashLabel transcriptHash)).CanFlow (k.label tr) tr.erase := by
        simp_all [KdfExpand.KdfExpandInvariant.label]
      have: stateTxHashLabel transcriptHash = (stateLabel me transcript).join (stateLabel st.recipient transcript) := by
        simp_all [PersistentLocalState.LocalStateInv.Invariant]
        have := stateTxHashLabel_eq transcript
        grind
      have: ((dhss.label tr).meet (keyLabelOtherTurn me st.recipient (transcript.tail))).CanFlow (k_prk.label tr) tr.erase := by
        simp_all [PersistentLocalState.LocalStateInv.Invariant]
        grind [Label.canFlow_trans]
      have: (stateLabel me transcript.tail).CanFlow (st.myDhSk.label tr) tr.erase := by simp_all [PersistentLocalState.LocalStateInv.Invariant]; grind
      grind [Label.CanFlow]
    simp_all [Signature.SignPred.Pred, LongTermKeys.IsLongTermPublicKey, LongTermKeys.label]
    have := fun k' => isKeyMyTurn_isKeyOtherTurn transcript k k'
    grind
  step_intro
  step by
    simp only [PersistentLocalState.LocalStateInv.Invariant]
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; simp_all only [PersistentLocalState.LocalStateInv.Invariant]; grind
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro; grind
    apply And.intro
    · have := eventLogged_receiveUpdate_dhPk_label me st.recipient st.transcript st.k tr
      simp_all [PersistentLocalState.LocalStateInv.Invariant]
      grind
    apply And.intro; grind
    apply And.intro
    · have: (k.label tr).CanFlow (stateTxHashLabel transcriptHash) tr.erase := by simp_all only [KdfExpand.KdfExpandInvariant.label]; grind [Label.canFlow_trans]
      simp_all [PersistentLocalState.LocalStateInv.Invariant]
      have := stateTxHashLabel_eq transcript
      grind
    have := eventLogged_receiveUpdate_key_label me st.recipient st.transcript st.k tr
    have: 2 ≤ transcript.length := by simp_all only [PersistentLocalState.LocalStateInv.Invariant]; grind
    apply And.intro; grind
    grind
  grind

@[instance]
theorem StateMyTurn.compromise.proof (stHandle: Nat): HoareTriple (StateMyTurn.compromise stHandle) (fun _ => True) (fun _ _ => True)
:= by unfold StateMyTurn.compromise; step; grind

@[instance]
theorem StateOtherTurn.compromise.proof (stHandle: Nat): HoareTriple (StateOtherTurn.compromise stHandle) (fun _ => True) (fun _ _ => True)
:= by unfold StateOtherTurn.compromise; step; grind

end Proofs

section ReachabilityImpliesInvariant

variable [HasTraceInvariant]

-- Future work: the following section is boilerplate that could be meta-programmed
section
public instance: Trace.invariant_of_reachable.Part initiate.transitionSystem := .mk (fun (me, other, mySigKeyHandle) => initiate.proof me other mySigKeyHandle)
public instance: Trace.invariant_of_reachable.Part processInitiate.transitionSystem := .mk (fun (me, other, otherVerifKeyHandle, msgHandle) => processInitiate.proof me other otherVerifKeyHandle msgHandle)
public instance: Trace.invariant_of_reachable.Part sendUpdate.transitionSystem := .mk (fun (me, mySigKeyHandle, stHandle) => sendUpdate.proof me mySigKeyHandle stHandle)
public instance: Trace.invariant_of_reachable.Part processUpdate.transitionSystem := .mk (fun (me, otherVerifKeyHandle, stHandle, msgHandle) => processUpdate.proof me otherVerifKeyHandle stHandle msgHandle)
public instance: Trace.invariant_of_reachable.Part StateMyTurn.compromise.transitionSystem := .mk (fun (stHandle) => StateMyTurn.compromise.proof stHandle)
public instance: Trace.invariant_of_reachable.Part StateOtherTurn.compromise.transitionSystem := .mk (fun (stHandle) => StateOtherTurn.compromise.proof stHandle)
end

#combine into Trace.invariant_of_reachable from
  Network,
  Random,
  LongTermKeys "Ratchet PKI",
  initiate,
  processInitiate,
  sendUpdate,
  processUpdate,
  StateMyTurn.compromise,
  StateOtherTurn.compromise,

end ReachabilityImpliesInvariant

section LabelLemma

variable [HasTraceInvariant]

theorem isCorrupt_keyLabelMyTurn
  (me recipient: Participant) (transcript: Transcript) (tr: ExecTrace)
  : (keyLabelMyTurn me recipient transcript).IsCorrupt tr = (
      (
        transcript.length ≤ 1 ∨
        StateCompromised me transcript tr ∨
        StateCompromised me transcript.tail tr ∨
        StateCompromised recipient transcript tr
      ) ∨ (
        (keyLabelOtherTurn me recipient transcript.tail).IsCorrupt tr ∧
        (labelBeforeEvent (ltkLabel recipient) me recipient transcript).IsCorrupt tr
      )
    )
:= by
  have: StateCompromised me transcript.tail tr → (keyLabelOtherTurn me recipient transcript.tail).IsCorrupt tr := by
    unfold keyLabelOtherTurn
    split
    · grind
    · grind
    simp [stateLabel]
    grind
  unfold keyLabelMyTurn
  split
  · grind
  · grind
  simp [stateLabel]
  grind

theorem isCorrupt_keyLabelOtherTurn
  (me recipient: Participant) (transcript: Transcript) (tr: ExecTrace)
  : (keyLabelOtherTurn me recipient transcript).IsCorrupt tr = (
      (
        transcript.length ≤ 1 ∨
        StateCompromised me transcript tr ∨
        StateCompromised recipient transcript tr ∨
        StateCompromised recipient transcript.tail tr
      ) ∨ (
        (keyLabelMyTurn me recipient transcript.tail).IsCorrupt tr ∧
        (labelBeforeEvent (ltkLabel recipient) me recipient transcript.tail).IsCorrupt tr
      )
    )
:= by
  have: StateCompromised recipient transcript.tail tr → (keyLabelMyTurn me recipient transcript.tail).IsCorrupt tr := by
    unfold keyLabelMyTurn
    split
    · grind
    · grind
    simp [stateLabel]
    grind
  unfold keyLabelOtherTurn
  split
  · grind
  · grind
  simp [stateLabel]
  grind

theorem compromised_of_isCorrupt_keyLabelMyTurn_aux
  (me recipient: Participant) (transcript: Transcript) (tr: ExecTrace)
  : (keyLabelOtherTurn me recipient transcript).IsCorrupt tr →
    ¬ (labelBeforeEvent (ltkLabel recipient) me recipient transcript.tail).IsCorrupt tr →
    (
      transcript.length ≤ 1 ∨
      StateCompromised me transcript tr ∨
      StateCompromised recipient transcript tr ∨
      StateCompromised recipient transcript.tail tr
    )
:= by
  conv =>
    lhs
    rewrite [isCorrupt_keyLabelOtherTurn]
  grind

theorem compromised_of_isCorrupt_keyLabelMyTurn
  (me recipient: Participant) (transcript: Transcript) (tr: ExecTrace)
  : (keyLabelMyTurn me recipient transcript).IsCorrupt tr → (
      (
        transcript.length ≤ 1 ∨
        StateCompromised me transcript tr ∨
        StateCompromised me transcript.tail tr ∨
        StateCompromised recipient transcript tr
      ) ∨ (
        ∃ previousTranscript,
          previousTranscript <:+ transcript ∧
          1 ≤ previousTranscript.length ∧
          (previousTranscript.length % 2) = (transcript.length % 2) ∧
          (labelBeforeEvent (ltkLabel recipient) me recipient previousTranscript).IsCorrupt tr ∧ (
            previousTranscript.length ≤ 2 ∨
            StateCompromised me previousTranscript tr ∨
            StateCompromised me previousTranscript.tail tr ∨
            StateCompromised recipient previousTranscript.tail tr ∨
            StateCompromised recipient previousTranscript.tail.tail tr
          )
      )
    )
:= by
  intro h_corrupt
  by_cases transcript.length ≤ 1
  · left; grind
  rewrite [isCorrupt_keyLabelMyTurn] at h_corrupt
  by_cases ¬ (labelBeforeEvent (ltkLabel recipient) me recipient transcript).IsCorrupt tr
  · left; grind
  cases h_corrupt
  · left; grind
  right
  rename_i h_corrupt
  obtain ⟨ h_key_corrupt, h_sig_corrupt ⟩ := h_corrupt
  by_cases (labelBeforeEvent (ltkLabel recipient) me recipient transcript.tail.tail).IsCorrupt tr
  · rewrite [isCorrupt_keyLabelOtherTurn] at h_key_corrupt
    cases h_key_corrupt
    · grind [List.tail_suffix]
    have := compromised_of_isCorrupt_keyLabelMyTurn me recipient transcript.tail.tail tr (by grind)
    cases this
    · by_cases transcript.length ≤ 2
      · exists transcript
        grind
      -- in the following, `grind` does case splitting
      -- and chooses between `exists transcript` and `exists transcript.tail.tail`!
      grind [List.tail_suffix]
    rename_i h
    obtain ⟨ previousTranscript, _, _ ⟩ := h
    exists previousTranscript
    grind [List.tail_suffix]
  have := compromised_of_isCorrupt_keyLabelMyTurn_aux _ _ _ _ h_key_corrupt (by grind)
  exists transcript
  grind [List.tail_suffix]
termination_by transcript.length
decreasing_by grind [cases List]

theorem compromised_of_isCorrupt_keyLabelOtherTurn
  (me recipient: Participant) (transcript: Transcript) (tr: ExecTrace)
  : (keyLabelOtherTurn me recipient transcript).IsCorrupt tr → (
      (
        transcript.length ≤ 1 ∨
        StateCompromised me transcript tr ∨
        StateCompromised recipient transcript tr ∨
        StateCompromised recipient transcript.tail tr
      ) ∨ (
        ∃ previousTranscript,
          previousTranscript <:+ transcript.tail ∧
          1 ≤ previousTranscript.length ∧
          (previousTranscript.length % 2) = (transcript.tail.length % 2) ∧
          (labelBeforeEvent (ltkLabel recipient) me recipient previousTranscript).IsCorrupt tr ∧ (
            previousTranscript.length ≤ 2 ∨
            StateCompromised me previousTranscript tr ∨
            StateCompromised me previousTranscript.tail tr ∨
            StateCompromised recipient previousTranscript.tail tr ∨
            StateCompromised recipient previousTranscript.tail.tail tr
          )
      )
    )
:= by
  intro h_corrupt
  by_cases transcript.length ≤ 1
  · left; grind
  rewrite [isCorrupt_keyLabelOtherTurn] at h_corrupt
  cases h_corrupt
  · left; grind
  rename_i h_corrupt
  obtain ⟨ h_key_corrupt, h_sig_corrupt ⟩ := h_corrupt
  have := compromised_of_isCorrupt_keyLabelMyTurn _ _ _ _ h_key_corrupt
  cases this
  · grind [List.tail_suffix]
  right
  grind [List.tail_suffix]

theorem longTermKeyCompromised_of_isCorrupt_labelBeforeEvent_ltkLabel
  (me recipient: Participant) (transcript: Transcript)
  (tr: ExecTrace)
  : (∃ k, tr.EventLogged (RatchetEvent.receiveUpdate me recipient transcript k)) →
    (labelBeforeEvent (ltkLabel recipient) me recipient transcript).IsCorrupt tr →
    ∀ i k,
      tr.EventLoggedAt (RatchetEvent.receiveUpdate me recipient transcript k) i →
      (∃ spk, LongTermKeys.LongTermKeyCompromised "Ratchet PKI" recipient spk (tr.prefix i))
:= by
  intro h_ev h_corrupt
  simp only [labelBeforeEvent, ltkLabel] at h_corrupt
  have ⟨ i', ev, ⟨ k', h_ev' ⟩, h_ev'_logged ⟩ := Trace.exists_first_eventLoggedAt (fun ev => ∃ k, ev = (RatchetEvent.receiveUpdate me recipient transcript k)) tr (by grind)
  intro i k h_ev
  obtain ⟨ trBefore, _ ⟩ := h_corrupt
  have := Trace.prefix_length_of_le trBefore tr (by grind)
  have: ¬ tr.prefix (i'+1) ≤ trBefore := by grind
  have := DY.Trace.eventLoggedAt_of_le_of_lt_length (RatchetEvent.receiveUpdate me recipient transcript k) i (tr.prefix (i+1)) tr
  have := fun h => h_ev'_logged.right.right (i+1) (RatchetEvent.receiveUpdate me recipient transcript k) h (by grind) (by grind)
  have: trBefore.length ≤ i' := by grind
  have: i' < i+1 := by grind
  have: trBefore ≤ tr.prefix i := by grind
  grind

theorem logged_previous_transcript_of_logged_receive_update
  (me recipient: Participant) (transcript previousTranscript: Transcript) (tr: ProofTrace)
  : tr.Invariant →
    previousTranscript <:+ transcript →
    1 ≤ previousTranscript.length →
    (previousTranscript.length % 2) = (transcript.length % 2) →
    (∃ k, tr.erase.EventLogged (RatchetEvent.receiveUpdate me recipient transcript k)) →
    (∃ k, tr.erase.EventLogged (RatchetEvent.receiveUpdate me recipient previousTranscript k))
:= by
  intro h_inv h_suffix h_length1 h_length2
  have h_disj: (previousTranscript = transcript ∨ previousTranscript = transcript.tail) ∨ previousTranscript <:+ transcript.tail.tail := by
    obtain ⟨ pref, h_pref ⟩ := h_suffix
    grind
  cases h_disj
  · grind
  have: 3 ≤ transcript.length := by grind
  intro ⟨ k, h_ev ⟩
  apply logged_previous_transcript_of_logged_receive_update me recipient transcript.tail.tail previousTranscript tr (by grind) (by grind) (by grind) (by grind [cases List])
  have ⟨ _, h_ev' ⟩: (∃ k, tr.erase.EventLogged (RatchetEvent.sendUpdate me recipient transcript.tail k)) := by
    have h_ev_inv := Trace.eventInv_of_eventLogged _ _ h_inv h_ev
    simp only [ProtocolEvent.EventInv.Invariant] at h_ev_inv
    grind
  have ⟨ _, h_ev'' ⟩: (∃ k, tr.erase.EventLogged (RatchetEvent.receiveUpdate me recipient transcript.tail.tail k)) := by
    have h_ev_inv := Trace.eventInv_of_eventLogged _ _ h_inv h_ev'
    simp only [ProtocolEvent.EventInv.Invariant] at h_ev_inv
    grind
  grind


end LabelLemma

end DY.Example.Ratchet
