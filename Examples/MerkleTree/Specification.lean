module

public import DY.Trace
public import DY.Bytes
public import DY.EquationalTheory.Literal
public import DY.EquationalTheory.Concat
public import DY.EquationalTheory.Hash
public import DY.EquationalTheory.Sign
public import DY.Actions.Network
public import DY.Actions.Random
public import DY.Actions.ProtocolEvent
public import DY.Actions.PersistentLocalState
public import DY.Actions.LongTermKeys
public import DY.Comparse

namespace DY.Example.MerkleTree

section MerkleTreeStructures

public
inductive MerkleTreeNode (Bytes: Type) (α: Type) where
  | empty: MerkleTreeNode Bytes α
  | leaf: α → MerkleTreeNode Bytes α
  | internal: Bytes → Bytes → MerkleTreeNode Bytes α
deriving DecidableEq

end MerkleTreeStructures

-- Future work: the following section is boilerplate that could be meta-programmed
section MerkleTreeFormats

def MerkleTreeNode.Repr (Bytes α: Type) : Fin 3 → Type
  | 0 => Unit
  | 1 => α
  | 2 => Bytes × Bytes

def MerkleTreeNode.Repr.format (Bytes α: Type) [Comparse.BytesLike Bytes] (mf: Comparse.ExtensibleMessageFormat Bytes α): ∀ id, Comparse.ExtensibleMessageFormat Bytes (Repr Bytes α id)
  | 0 => Comparse.NonExtensibleMessageFormat.toExtensible .unit
  | 1 => mf
  | 2 => .prod (.unboundedBytes) (.bytes)

def MerkleTreeNode.format
  {Bytes: Type} [Comparse.BytesLike Bytes]
  {α: Type} (mf: Comparse.ExtensibleMessageFormat Bytes α)
  : Comparse.ExtensibleMessageFormat Bytes (MerkleTreeNode Bytes α)
:=
  .triviallyIsomorphic (.sigma (.fin8 3 (by decide)) (Repr.format Bytes α mf))
  (fun x =>
    match x with
    | ⟨ 0, () ⟩ => MerkleTreeNode.empty
    | ⟨ 1, x ⟩ => MerkleTreeNode.leaf x
    | ⟨ 2, (b1, b2) ⟩ => MerkleTreeNode.internal b1 b2
  )
  (fun x =>
    match x with
    | .empty => ⟨ 0, () ⟩
    | .leaf x => ⟨ 1, x ⟩
    | .internal b1 b2 => ⟨ 2, (b1, b2) ⟩
  )
  (by grind)
  (by grind)

instance
  {Bytes: Type} [Comparse.BytesLike Bytes]
  {α: Type} (mf: Comparse.ExtensibleMessageFormat Bytes α)
  [mf.IsUnambiguous]
  : ∀ id, ((MerkleTreeNode.Repr.format Bytes α mf id).IsUnambiguous)
| 0 | 1 | 2 => by
  dsimp only [MerkleTreeNode.Repr.format, MerkleTreeNode.Repr]
  infer_instance

instance
  {Bytes: Type} [Comparse.BytesLike Bytes]
  {α: Type} (mf: Comparse.ExtensibleMessageFormat Bytes α)
  [mf.IsUnambiguous]
  : ((MerkleTreeNode.format mf).IsUnambiguous)
:= by
  dsimp only [MerkleTreeNode.format]
  infer_instance

@[simp]
theorem MerkleTreeNode.format.wf_eq
  {Bytes: Type} [Comparse.BytesLike Bytes]
  {α: Type} (mf: Comparse.ExtensibleMessageFormat Bytes α)
  (pred: Bytes → Prop) [Comparse.BytesCompatiblePred pred]
  (x: MerkleTreeNode Bytes α)
  : (MerkleTreeNode.format mf).Wf pred x = (
      match x with
      | .empty => True
      | .leaf elem => mf.Wf pred elem
      | .internal left right => pred left ∧ pred right
    )
:= by
  cases x <;>
  simp [MerkleTreeNode.format, MerkleTreeNode.Repr.format, MerkleTreeNode.Repr]

end MerkleTreeFormats

section MerkleTreeDefs

-- adapted from Nat.nextPowerOfTwo
def previousPowerOfTwo (n : Nat) : Nat :=
  go 1 (by decide)
where
  go (power : Nat) (h : power > 0) : Nat :=
    if power * 2 < n then
      go (power * 2) (Nat.mul_pos h (by decide))
    else
      power
  termination_by n - power

/-- info: [(0, 1), (1, 1), (2, 1), (3, 2), (4, 2), (5, 4), (6, 4), (7, 4), (8, 4), (9, 8)] -/
#guard_msgs in
#eval List.range 10 |>.map (fun n => (n, previousPowerOfTwo n))

theorem previousPowerOfTwo_lt (n: Nat): 2 ≤ n → previousPowerOfTwo n < n := by
  apply previousPowerOfTwo.go_lt
where
  previousPowerOfTwo.go_lt
    (n: Nat) (power: Nat) (h: power > 0)
    : power < n →
      previousPowerOfTwo.go n power h < n
  := by
    fun_induction previousPowerOfTwo.go n power h <;> grind

grind_pattern previousPowerOfTwo_lt => previousPowerOfTwo n

theorem le_previousPowerOfTwo_mul_two (n: Nat): n ≤ (previousPowerOfTwo n)*2 := by
  apply previousPowerOfTwo.le_go_mul_two
where
  previousPowerOfTwo.le_go_mul_two
    (n: Nat) (power: Nat) (h: power > 0)
    : n ≤ (previousPowerOfTwo.go n power h)*2
  := by
    fun_induction previousPowerOfTwo.go n power h <;> grind

grind_pattern le_previousPowerOfTwo_mul_two => previousPowerOfTwo n

mutual

def merkleTreeHashInput
  {Bytes: Type}
  [Comparse.BytesLike Bytes] [DY.Hash.CanHash Bytes]
  {α: Type} (mf: Comparse.ExtensibleMessageFormat Bytes α)
  (l: List α)
  : MerkleTreeNode Bytes α
:=
  match _: l with
  | [] =>
    .empty
  | [x] =>
    .leaf x
  | _::_::_ =>
    let k := previousPowerOfTwo l.length
    .internal (merkleTreeHash mf (l.take k)) (merkleTreeHash mf (l.drop k))
termination_by (l.length, 0)
decreasing_by all_goals grind

public
def merkleTreeHash
  {Bytes: Type}
  [Comparse.BytesLike Bytes] [DY.Hash.CanHash Bytes]
  {α: Type} (mf: Comparse.ExtensibleMessageFormat Bytes α)
  (l: List α)
  : Bytes
:=
  let node := merkleTreeHashInput mf l
  DY.Hash.hash ((MerkleTreeNode.format mf).serialize node)
termination_by (l.length, 1)
decreasing_by grind

end

public
def mkInclusionProof
  {Bytes: Type}
  [Comparse.BytesLike Bytes] [DY.Hash.CanHash Bytes]
  {α: Type} (mf: Comparse.ExtensibleMessageFormat Bytes α)
  (l: List α) (i: Nat) (h_i: i < l.length)
  : List Bytes
:=
  match _: l with
  | [x] => []
  | _::_::_ =>
    let k := previousPowerOfTwo l.length
    if _: i < k then
      (merkleTreeHash mf (l.drop k))::(mkInclusionProof mf (l.take k) i (by grind))
    else
      (merkleTreeHash mf (l.take k))::(mkInclusionProof mf (l.drop k) (i-k) (by grind))
termination_by l.length
decreasing_by all_goals grind

mutual

def inclusionProofToRootHashInput
  {Bytes: Type}
  [Comparse.BytesLike Bytes] [DY.Hash.CanHash Bytes]
  {α: Type} (mf: Comparse.ExtensibleMessageFormat Bytes α)
  (proof: List Bytes) (leaf: α)
  (i: Nat) (length: Nat)
  : MerkleTreeNode Bytes α
:=
  match proof with
  | [] => .leaf leaf
  | h::t =>
    let k := previousPowerOfTwo length
    if _: i < k then
      .internal (inclusionProofToRootHash mf t leaf i k) h
    else
      .internal h (inclusionProofToRootHash mf t leaf (i-k) (length-k))

def inclusionProofToRootHash
  {Bytes: Type}
  [Comparse.BytesLike Bytes] [DY.Hash.CanHash Bytes]
  {α: Type} (mf: Comparse.ExtensibleMessageFormat Bytes α)
  (proof: List Bytes) (leaf: α)
  (i: Nat) (length: Nat)
  : Bytes
:=
  DY.Hash.hash ((MerkleTreeNode.format mf).serialize (inclusionProofToRootHashInput mf proof leaf i length))

end

/-
  Sanity check: computing the root hash from an inclusion proof yields the correct root hash.
-/
theorem inclusionProofToRootHash_mkInclusionProof
  {Bytes: Type}
  [Comparse.BytesLike Bytes] [DY.Hash.CanHash Bytes]
  {α: Type} (mf: Comparse.ExtensibleMessageFormat Bytes α)
  (l: List α) (i: Nat) (h_i: i < l.length)
  : inclusionProofToRootHash mf (mkInclusionProof mf l i h_i) l[i] i l.length = merkleTreeHash mf l
:= by
  fun_induction mkInclusionProof mf l i h_i <;>
  grind [inclusionProofToRootHash, merkleTreeHash, inclusionProofToRootHashInput, merkleTreeHashInput]

/-
  Interesting fact:
  an inclusion proof for the last element of the list
  gives the correct root hash when computed for an index out-of-bounds.
  The reason is that for both the last index and index out-of-bounds,
  the else branch from `inclusionProofToRootHashInput` is always taken.
  This shows why when checking the inclusion proof,
  we must check that the index is in bounds of the (claimed) list length.
-/
theorem inclusionProofToRootHash_mkInclusionProof_of_length_le
  {Bytes: Type}
  [Comparse.BytesLike Bytes] [DY.Hash.CanHash Bytes]
  {α: Type} (mf: Comparse.ExtensibleMessageFormat Bytes α)
  (l: List α)
  (i: Nat) (h_i: i+1 = l.length)
  (j: Nat) (h_j: l.length ≤ j)
  : inclusionProofToRootHash mf (mkInclusionProof mf l i (by grind)) (l[i]'(by grind)) j l.length = merkleTreeHash mf l
:= by
  fun_induction mkInclusionProof mf l i (by grind) generalizing j <;>
  grind [inclusionProofToRootHash, merkleTreeHash, inclusionProofToRootHashInput, merkleTreeHashInput]

public
def checkInclusionProof
  {Bytes: Type} [DecidableEq Bytes]
  [Comparse.BytesLike Bytes] [DY.Hash.CanHash Bytes]
  {α: Type} (mf: Comparse.ExtensibleMessageFormat Bytes α)
  (proof: List Bytes) (leaf: α) (i: Nat)
  (rootHash: Bytes) (length: Nat)
  : Prop
:=
  inclusionProofToRootHash mf proof leaf i length = rootHash ∧
  i < length
deriving Decidable

end MerkleTreeDefs

-- Future work: the following section is boilerplate that could be meta-programmed
public section ExecBytesConfig

class HasExecBytes where
  [bytesFunc: Bytes.Def]
  [bytesFunc0: Bytes.Has Literal.BytesPart.Functor]
  [bytesFunc1: Bytes.Has Concat.BytesPart.Functor]
  [bytesFunc2: Bytes.Has Hash.BytesPart.Functor]
  [bytesFunc3: Bytes.Has Signature.BytesPart.Functor]
  [bytesFunc4: Bytes.Has Random.BytesPart.Functor]
  [bytesLen: Bytes.length.Def]
  [bytesLen0: Bytes.length.Has Literal.BytesPart.length]
  [bytesLen1: Bytes.length.Has Concat.BytesPart.length]
  [bytesLen2: Bytes.length.Has Hash.BytesPart.length]
  [bytesLen3: Bytes.length.Has Signature.BytesPart.length]
  [bytesLen4: Bytes.length.Has Random.BytesPart.length]
  [att: Bytes.AttackerKnows.Def]
  [att0: Bytes.AttackerKnows.Has Literal.attackerKnows]
  [att1: Bytes.AttackerKnows.Has Concat.attackerKnows]
  [att2: Bytes.AttackerKnows.Has Hash.attackerKnows]
  [att3: Bytes.AttackerKnows.Has Signature.attackerKnows]
  [att4: Bytes.AttackerKnows.Has Random.attackerKnows]

attribute [reducible, scoped instance] HasExecBytes.bytesFunc
attribute [reducible, scoped instance] HasExecBytes.bytesFunc0
attribute [reducible, scoped instance] HasExecBytes.bytesFunc1
attribute [reducible, scoped instance] HasExecBytes.bytesFunc2
attribute [reducible, scoped instance] HasExecBytes.bytesFunc3
attribute [reducible, scoped instance] HasExecBytes.bytesFunc4
attribute [reducible, scoped instance] HasExecBytes.bytesLen
attribute [           scoped instance] HasExecBytes.bytesLen0
attribute [           scoped instance] HasExecBytes.bytesLen1
attribute [           scoped instance] HasExecBytes.bytesLen2
attribute [           scoped instance] HasExecBytes.bytesLen3
attribute [           scoped instance] HasExecBytes.bytesLen4
attribute [reducible, scoped instance] HasExecBytes.att
attribute [           scoped instance] HasExecBytes.att0
attribute [           scoped instance] HasExecBytes.att1
attribute [           scoped instance] HasExecBytes.att2
attribute [           scoped instance] HasExecBytes.att3
attribute [           scoped instance] HasExecBytes.att4

end ExecBytesConfig

public section Structures

variable [HasExecBytes]

structure SignedRootHashTBS where
  rootHash: Bytes
  length: Nat

structure SignedRootHash where
  tbs: SignedRootHashTBS
  sig: Bytes

structure ElementAndInclusionProof where
  element: Bytes
  i: Nat
  inclusionProof: List Bytes

structure ServerState where
  elements: List Bytes

inductive MerkleTreeEvent where
  | serverAuthenticated (server: Participant) (msg: Bytes)
  | clientAccept (server: Participant) (msg: Bytes)
deriving DecidableEq

end Structures

-- Future work: the following section is boilerplate that could be meta-programmed
public section Formats

open DY.Comparse

variable [HasExecBytes]

instance SignedRootHashTBS.ps : ParseableSerializableNonExtensible SignedRootHashTBS := .mk <|
  .triviallyIsomorphic
  (.prod .unboundedBytes .unboundedNat)
  (fun ⟨ rootHash, length ⟩ => { rootHash, length })
  (fun { rootHash, length } => ⟨ rootHash, length ⟩)

theorem SignedRootHashTBS.isWellFormed_eq
  (pre: Bytes → τ → Prop) [BytesCompatibleTracePred pre] (x: SignedRootHashTBS) (tr: τ):
  IsWellFormed pre x tr = pre x.rootHash tr
:= by
  simp [IsWellFormed, ParseableSerializable.mf, ParseableSerializableNonExtensible.mf]

grind_pattern SignedRootHashTBS.isWellFormed_eq => IsWellFormed pre x tr
grind_pattern [grind_mono] SignedRootHashTBS.isWellFormed_eq => IsWellFormed pre x tr

instance SignedRootHash.ps : ParseableSerializableNonExtensible SignedRootHash := .mk <|
  .triviallyIsomorphic
  (.prod SignedRootHashTBS.ps.mf .unboundedBytes)
  (fun ⟨ tbs, sig ⟩ => { tbs, sig })
  (fun { tbs, sig } => ⟨ tbs, sig ⟩)

theorem SignedRootHash.isWellFormed_eq
  (pre: Bytes → τ → Prop) [BytesCompatibleTracePred pre] (x: SignedRootHash) (tr: τ):
  IsWellFormed pre x tr = (
    IsWellFormed pre x.tbs tr ∧
    pre x.sig tr
  )
:= by
  simp [IsWellFormed, ParseableSerializable.mf, ParseableSerializableNonExtensible.mf]

grind_pattern SignedRootHash.isWellFormed_eq => IsWellFormed pre x tr
grind_pattern [grind_mono] SignedRootHash.isWellFormed_eq => IsWellFormed pre x tr

instance ElementAndInclusionProof.ps: ParseableSerializable ElementAndInclusionProof := .mk <|
  .triviallyIsomorphic
  (.prod .unboundedBytes (.prod .unboundedNat (.list .unboundedBytes)))
  (fun ⟨ element, i, inclusionProof ⟩ => { element, i, inclusionProof })
  (fun { element, i, inclusionProof } => ⟨ element, i, inclusionProof ⟩)

theorem ElementAndInclusionProof.isWellFormed_eq
  (pre: Bytes → τ → Prop) [BytesCompatibleTracePred pre] (x: ElementAndInclusionProof) (tr: τ):
  IsWellFormed pre x tr = (
    pre x.element tr ∧
    (∀ b, b ∈ x.inclusionProof → pre b tr)
  )
:= by
  simp [IsWellFormed, ParseableSerializable.mf]

grind_pattern ElementAndInclusionProof.isWellFormed_eq => IsWellFormed pre x tr
grind_pattern [grind_mono] ElementAndInclusionProof.isWellFormed_eq => IsWellFormed pre x tr

instance ServerState.ps: ParseableSerializable ServerState := .mk <|
  .triviallyIsomorphic
  (.list .unboundedBytes)
  (ServerState.mk)
  (ServerState.elements)

theorem ServerState.isWellFormed_eq
  (pre: Bytes → τ → Prop) [BytesCompatibleTracePred pre] (x: ServerState) (tr: τ):
  IsWellFormed pre x tr = (
    ∀ element, element ∈ x.elements → pre element tr
  )
:= by
  simp [IsWellFormed, ParseableSerializable.mf]

grind_pattern ServerState.isWellFormed_eq => IsWellFormed pre x tr
grind_pattern [grind_mono] ServerState.isWellFormed_eq => IsWellFormed pre x tr

end Formats

-- Future work: the following section is boilerplate that could be meta-programmed
public section ExecTraceConfig

class HasExecTrace extends HasExecBytes where
  [traceExec: ExecTrace.Def]
  [traceExec0: ExecTrace.Has Network.TracePart.Exec]
  [traceExec1: ExecTrace.Has Random.TracePart.Exec]
  [traceExec2: ExecTrace.Has (ProtocolEvent.TracePart.Exec MerkleTreeEvent)]
  [traceExec3: ExecTrace.Has (LongTermKeys.TracePart.Exec "MerkleTree PKI")]
  [traceExec4: ExecTrace.Has (PersistentLocalState.CompromisableState.TracePart.Exec ServerState)]
  [attBase: Trace.BaseAttackerKnows.Def]

attribute [reducible, scoped instance] HasExecTrace.traceExec
attribute [reducible, scoped instance] HasExecTrace.traceExec0
attribute [reducible, scoped instance] HasExecTrace.traceExec1
attribute [reducible, scoped instance] HasExecTrace.traceExec2
attribute [reducible, scoped instance] HasExecTrace.traceExec3
attribute [reducible, scoped instance] HasExecTrace.traceExec4
attribute [reducible, scoped instance] HasExecTrace.attBase

end ExecTraceConfig

public section Specification

variable [HasExecTrace]

instance: LongTermKeys.ExecConfig "MerkleTree PKI" Signature.vk where

def Server.authenticate (server: Participant) (msgHandles: List Nat) (skHandle: Nat): Traceful (Nat × Nat) := do
  let mut elements := #[]
  for handle in msgHandles do
    let msg ← Network.receiveMessage handle
    ProtocolEvent.logEvent (MerkleTreeEvent.serverAuthenticated server msg)
    elements := elements.push msg
  let sk ← LongTermKeys.getPrivateKey "MerkleTree PKI" server skHandle

  let rootHash := merkleTreeHash (.bytes) elements.toList
  let tbs: SignedRootHashTBS := { rootHash, length := elements.size }
  let tbsBytes: Bytes := Comparse.serialize tbs
  let sigNonce ← Random.genRand 32
  let sig := Signature.sign sk sigNonce tbsBytes
  let msg: SignedRootHash := { tbs, sig }

  let msgHandle ← Network.sendMessage (Comparse.serialize msg)
  let stHandle ← PersistentLocalState.storeLocalState server ({ elements := elements.toList}: ServerState)
  return (msgHandle, stHandle)

def Server.proveInclusion (server: Participant) (i: Nat) (stHandle: Nat): Traceful Nat := do
  let st: ServerState ← PersistentLocalState.getLocalState server stHandle
  let elements: List Bytes := st.elements
  -- the line below is like a dependent version of `guard (i < elements.length)`
  if h_i: ¬ (i < elements.length) then failure else
  let msg: ElementAndInclusionProof := {
    element := elements[i]
    i := i
    inclusionProof := mkInclusionProof (.bytes) elements i (by grind)
  }
  let msgHandle ← Network.sendMessage (Comparse.serialize msg)
  return msgHandle

def Client.checkInclusion (server: Participant) (msgSigHandle: Nat) (msgInclHandle: Nat) (pkHandle: Nat): Traceful Unit := do
  let vk ← LongTermKeys.getPublicKey "MerkleTree PKI" server pkHandle
  let signedRootBytes ← Network.receiveMessage msgSigHandle
  let signedRoot: SignedRootHash ← Comparse.parse signedRootBytes
  let elementBytes ← Network.receiveMessage msgInclHandle
  let element: ElementAndInclusionProof ← Comparse.parse elementBytes

  guard (Signature.verify vk (Comparse.serialize signedRoot.tbs) signedRoot.sig)
  guard (checkInclusionProof (.bytes) element.inclusionProof element.element element.i signedRoot.tbs.rootHash signedRoot.tbs.length)

  ProtocolEvent.logEvent (MerkleTreeEvent.clientAccept server element.element)

def ServerState.compromise (stHandle: Nat): Traceful Nat := do
  PersistentLocalState.compromise ServerState stHandle

end Specification

public section Reachability

variable [HasExecTrace]

-- Future work: the following section is boilerplate that could be meta-programmed
@[expose] public section
def Server.authenticate.transitionSystem: TransitionSystem := .make (fun (server, msgHandles, skHandle) => Server.authenticate server msgHandles skHandle)
def Server.proveInclusion.transitionSystem: TransitionSystem := .make (fun (server, i, stHandle) => Server.proveInclusion server i stHandle)
def Client.checkInclusion.transitionSystem: TransitionSystem := .make (fun (server, msgSigHandle, msgInclHandle, pkHandle) => Client.checkInclusion server msgSigHandle msgInclHandle pkHandle)
def ServerState.compromise.transitionSystem: TransitionSystem := .make (fun stHandle => ServerState.compromise stHandle)
end

#combine into TransitionSystem from
  Network,
  Random,
  LongTermKeys "MerkleTree PKI",
  Server.authenticate,
  Server.proveInclusion,
  Client.checkInclusion,
  ServerState.compromise,

end Reachability

end DY.Example.MerkleTree
