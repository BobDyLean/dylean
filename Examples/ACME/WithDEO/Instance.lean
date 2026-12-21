module

public import Examples.ACME.Specification
public import Examples.ACME.WithDEO.SignDEO

namespace DY.Example.ACME.WithDEO

public section

combine% def BytesParts := ...CommonBytesParts, SignDEO

combine% toplevel Bytes, Bytes.length, Bytes.AttackerKnows from ...BytesParts

instance: HasExecBytes where

combine% toplevel ExecTrace, Trace.BaseAttackerKnows from ...TraceParts

instance: HasExecTrace where

end

end DY.Example.ACME.WithDEO
