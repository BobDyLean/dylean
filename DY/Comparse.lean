module

public import Comparse
public import DY.Bytes
public import DY.EquationalTheory.Literal
public import DY.EquationalTheory.Concat

namespace DY.Comparse

variable [Bytes.Def] [Bytes.length.Def]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.length.Has Literal.BytesPart.length]
variable [Bytes.Has Concat.BytesPart.Functor] [Bytes.length.Has Concat.BytesPart.length]

public
instance: Comparse.BytesLike Bytes where
  length := Bytes.length

  empty := Literal.literalToBytes .empty
  length_empty := by simp

  recognizeEmpty b := b = Literal.literalToBytes .empty
  recognizeEmpty_iff b := by simp

  concat := Concat.concat
  length_concat := by simp

  split := Concat.split
  length_split := by grind [Concat.length_split]

  split_concat := Concat.split_concat

  concat_split buf i := by grind [Concat.concat_split]

  toByteArray := Literal.bytesToLiteral
  fromByteArray := Literal.literalToBytes

  length_fromByteArray := by simp

  toByteArray_fromByteArray := Literal.bytesToLiteral_literalToBytes

  fromByteArray_toByteArray := by grind [Literal.literalToBytes_bytesToLiteral]

public
class ParseableSerializable (a: Type) where
  mf: Comparse.ExtensibleMessageFormat Bytes a
  [mf_na: mf.IsUnambiguous]
  [mf_ur: mf.HasUniqueRepresentation]

attribute [instance] ParseableSerializable.mf_na
attribute [instance] ParseableSerializable.mf_ur

public
class ParseableSerializableNonExtensible (a: Type) where
  mf: Comparse.NonExtensibleMessageFormat Bytes a
  [mf_na: mf.IsUnambiguous]
  [mf_ur: mf.HasUniqueRepresentation]

attribute [instance] ParseableSerializableNonExtensible.mf_na
attribute [instance] ParseableSerializableNonExtensible.mf_ur

public
instance (a: Type) [inst: ParseableSerializableNonExtensible a]: ParseableSerializable a where
  mf := inst.mf.toExtensible

public
def parse {a: Type} [ParseableSerializable a] (buf: Bytes): Err a :=
  ParseableSerializable.mf.parse buf

public
def serialize {a: Type} [ParseableSerializable a] (x: a): Bytes :=
  ParseableSerializable.mf.serialize x

@[simp]
public
theorem parse_serialize
  {a: Type} [ParseableSerializable a]
  (x: a)
  : parse (serialize x) = some x
:= by
  simp [parse, serialize, Comparse.ExtensibleMessageFormat.IsUnambiguous.parse_serialize]

grind_pattern parse_serialize => parse (serialize x)

@[grind inj]
public
theorem serialize_injective
  {a: Type} [ParseableSerializable a]
  : Function.Injective (serialize: a → Bytes)
:= by
  simp only [Function.Injective]
  grind [parse_serialize]

theorem serialize_parse
  {a: Type} [ParseableSerializable a]
  (buf: Bytes) (x: a)
  : parse buf = some x →
    buf = serialize x
:= by
  simp only [parse, serialize]
  grind [Comparse.ExtensibleMessageFormat.HasUniqueRepresentation.serialize_parse]

public
def FormatRel [ParseableSerializable a] (buf: Bytes) (x: a): Prop :=
  buf = serialize x

public
instance [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def] [ParseableSerializable a]:
  HoareTriple
    (parse buf: Err a)
    (fun _ => True)
    (fun res _ => FormatRel buf res)
where
  pf := by
    simp only [Triple, wp, FormatRel, OptionT.run]
    grind [serialize_parse]

public
theorem formatRel_serialize [ParseableSerializable a] (x: a):
  (FormatRel (serialize x) x)
:= by
  simp [FormatRel]

grind_pattern formatRel_serialize => serialize x
grind_pattern [grind_mono] formatRel_serialize => serialize x

public
theorem formatRel_parse [ParseableSerializable a] (b: Bytes):
  match (parse b: Err a) with
  | none => True
  | some x => FormatRel b x
:= by
  grind [FormatRel, serialize_parse]

grind_pattern formatRel_parse => parse (a := a) b

public
class BytesCompatibleTracePred (pre: Bytes → τ → Prop) where
  pf: ∀ tr: τ, Comparse.BytesCompatiblePred (pre · tr)

public
instance (pre: Bytes → τ → Prop) [inst: BytesCompatibleTracePred pre] (tr: τ): Comparse.BytesCompatiblePred (pre · tr) := inst.pf tr

public
instance
  [ExecTrace.Def] [ProofTrace.Def]
  [Bytes.WellFormed.Def]
  -- TODO: `Bytes.WellFormed` does not have Has + HasStep lemma, hence the `Literal.Literal` or `Concat.Concat`
  [Bytes.WellFormed.Has Literal.Literal.BytesPart.invariants.WellFormed] [Bytes.WellFormed.Has Concat.Concat.BytesPart.invariants.WellFormed]
  : BytesCompatibleTracePred Bytes.WellFormed
where
  pf tr := {
    pred_empty := by
      simp [Comparse.BytesLike.empty]
    pred_concat := by
      simp [Comparse.BytesLike.concat]
      grind
    pred_split := by
      intro buf i
      have := Concat.split.wellFormed buf i tr
      simp [Comparse.BytesLike.split]
      grind
    pred_fromByteArray := by
      simp [Comparse.BytesLike.fromByteArray]
  }

public
instance
  [ExecTrace.Def] [ProofTrace.Def]
  [Bytes.Invariants.Def]
  [Bytes.Invariants.Has Literal.BytesPart.invariants] [Bytes.Invariants.Has Concat.BytesPart.invariants]
  : BytesCompatibleTracePred Bytes.Invariant
where
  pf tr := {
    pred_empty := by
      simp [Comparse.BytesLike.empty]
    pred_concat := by
      simp [Comparse.BytesLike.concat]
      grind
    pred_split := by
      intro buf i
      have := Concat.split.invariant buf i tr
      simp [Comparse.BytesLike.split]
      grind
    pred_fromByteArray := by
      simp [Comparse.BytesLike.fromByteArray]
  }

public
instance
  [ExecTrace.Def] [ProofTrace.Def]
  [Bytes.Invariants.Def]
  [Bytes.Invariants.Has Literal.BytesPart.invariants] [Bytes.Invariants.Has Concat.BytesPart.invariants]
  : BytesCompatibleTracePred Bytes.Publishable
where
  pf tr := {
    pred_empty := by
      simp [Bytes.Publishable, Comparse.BytesLike.empty]
      grind
    pred_concat := by
      simp [Bytes.Publishable, Comparse.BytesLike.concat]
      grind
    pred_split := by
      intro buf i
      have := Concat.split.invariant buf i tr
      have := Concat.split.label buf i tr
      simp [Bytes.Publishable, Comparse.BytesLike.split]
      grind
    pred_fromByteArray := by
      simp [Bytes.Publishable, Comparse.BytesLike.fromByteArray]
      grind
  }

public
instance
  [ExecTrace.Def] [ProofTrace.Def]
  [Bytes.Invariants.Def]
  [Bytes.Invariants.Has Literal.BytesPart.invariants] [Bytes.Invariants.Has Concat.BytesPart.invariants]
  (l: Label)
  : BytesCompatibleTracePred (Bytes.KnowableBy l)
where
  pf tr := {
    pred_empty := by
      simp [Bytes.KnowableBy, Comparse.BytesLike.empty]
      grind
    pred_concat := by
      simp [Bytes.KnowableBy, Comparse.BytesLike.concat]
      grind
    pred_split := by
      intro buf i
      have := Concat.split.invariant buf i tr
      have := Concat.split.label buf i tr
      simp [Bytes.KnowableBy, Comparse.BytesLike.split]
      grind
    pred_fromByteArray := by
      simp [Bytes.KnowableBy, Comparse.BytesLike.fromByteArray]
      grind
  }

public
instance
  [ExecTrace.Def]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  [Bytes.AttackerKnows.Has Literal.attackerKnows] [Bytes.AttackerKnows.Has Concat.attackerKnows]
  : BytesCompatibleTracePred Bytes.AttackerKnows
where
  pf tr := {
    pred_empty := by
      simp only [Comparse.BytesLike.empty]
      grind [Literal.attackerKnows_literalToBytes]
    pred_concat := by
      simp only [Comparse.BytesLike.concat]
      grind[Concat.attackerKnows_concat]
    pred_split := by
      intro buf i
      have := Concat.attackerKnows_split buf i tr
      simp only [Comparse.BytesLike.split]
      grind
    pred_fromByteArray := by
      simp only [Comparse.BytesLike.fromByteArray]
      grind [Literal.attackerKnows_literalToBytes]
  }

@[expose]
public
def IsWellFormed [ParseableSerializable a] (pre: Bytes → τ → Prop) (x: a) (tr: τ): Prop :=
  ParseableSerializable.mf.Wf (pre · tr) x

public
theorem isWellFormed_of_formatRel [ParseableSerializable a] (pre: Bytes → τ → Prop) (buf: Bytes) (x: a) (tr: τ):
  FormatRel buf x →
  (pre buf tr = IsWellFormed pre x tr)
:= by
  simp [FormatRel, serialize, IsWellFormed]
  simp_all [Comparse.ExtensibleMessageFormat.wf_eq]

public
theorem wellFormed_of_formatRel [ExecTrace.Def] [ProofTrace.Def] [Bytes.WellFormed.Def] [ParseableSerializable a]:
  ∀ (buf: Bytes) (x: a) (tr: ProofTrace),
  FormatRel buf x →
  (buf.WellFormed tr = IsWellFormed Bytes.WellFormed x tr)
:=
  isWellFormed_of_formatRel Bytes.WellFormed

grind_pattern wellFormed_of_formatRel => FormatRel buf x, buf.WellFormed tr

@[simp]
public
theorem wellFormed_serialize [ExecTrace.Def] [ProofTrace.Def] [Bytes.WellFormed.Def] [ParseableSerializable a]:
  ∀ (x: a) (tr: ProofTrace),
  ((serialize x).WellFormed tr = IsWellFormed Bytes.WellFormed x tr)
:= by grind

public
theorem invariant_of_formatRel [ExecTrace.Def] [ProofTrace.Def] [Bytes.Invariant.Def] [ParseableSerializable a]:
  ∀ (buf: Bytes) (x: a) (tr: ProofTrace),
  FormatRel buf x →
  (buf.Invariant tr = IsWellFormed Bytes.Invariant x tr)
:=
  isWellFormed_of_formatRel Bytes.Invariant

grind_pattern invariant_of_formatRel => FormatRel buf x, buf.Invariant tr
grind_pattern [grind_mono] invariant_of_formatRel => FormatRel buf x, buf.Invariant tr

@[simp]
public
theorem invariant_serialize [ExecTrace.Def] [ProofTrace.Def] [Bytes.Invariants.Def] [ParseableSerializable a]:
  ∀ (x: a) (tr: ProofTrace),
  ((serialize x).Invariant tr = IsWellFormed Bytes.Invariant x tr)
:= by grind

public
theorem publishable_of_formatRel [ExecTrace.Def] [ProofTrace.Def] [Bytes.Invariants.Def] [ParseableSerializable a]:
  ∀ (buf: Bytes) (x: a) (tr: ProofTrace),
  FormatRel buf x →
  (buf.Publishable tr = IsWellFormed Bytes.Publishable x tr)
:=
  isWellFormed_of_formatRel Bytes.Publishable

grind_pattern publishable_of_formatRel => FormatRel buf x, Bytes.Publishable buf tr

@[simp]
public
theorem publishable_serialize [ExecTrace.Def] [ProofTrace.Def] [Bytes.Invariants.Def] [ParseableSerializable a]:
  ∀ (x: a) (tr: ProofTrace),
  ((serialize x).Publishable tr = IsWellFormed Bytes.Publishable x tr)
:= by grind

public
theorem attackerKnows_of_formatRel [ExecTrace.Def] [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def] [ParseableSerializable a]:
  ∀ (buf: Bytes) (x: a) (tr: ExecTrace),
  FormatRel buf x →
  (buf.AttackerKnows tr = IsWellFormed Bytes.AttackerKnows x tr)
:=
  isWellFormed_of_formatRel Bytes.AttackerKnows

grind_pattern attackerKnows_of_formatRel => FormatRel buf x, Bytes.AttackerKnows buf tr

@[simp]
public
theorem attackerKnows_serialize [ExecTrace.Def] [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def] [ParseableSerializable a]:
  ∀ (x: a) (tr: ExecTrace),
  ((serialize x).AttackerKnows tr = IsWellFormed Bytes.AttackerKnows x tr)
:= by grind

end DY.Comparse
