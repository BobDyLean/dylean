module

public import Examples.SignedDHKEM.Specification
public import Examples.SignedDHKEM.Proof

namespace DY.Example.SignedDHKEM

public section

combine% toplevel Bytes, Bytes.length, Bytes.AttackerKnows from ...BytesParts

instance: HasExecBytes where

combine% toplevel ExecTrace, Trace.BaseAttackerKnows from ...TraceParts

instance: HasExecTrace where

combine% toplevel ProofTrace from ...TraceParts

instance: HasProofTrace where

combine% toplevel Bytes.Invariants, Bytes.Invariants.Lawful from ...BytesParts

instance: HasBytesInvariants where

combine% toplevel Trace.Invariant, Trace.publishable_of_baseAttackerKnows from ...TraceParts

combine% toplevel Bytes.publishable_of_attackerKnows from ...BytesParts

instance: HasTraceInvariant where

end

end DY.Example.SignedDHKEM
