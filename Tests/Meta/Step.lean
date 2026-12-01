module

import DY.Trace
import DY.Bytes
import DY.Meta

open DY

namespace StepTest

variable [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
variable [Bytes.Def]
variable [Bytes.Invariants.Def]
variable [Bytes.Invariants.Lawful]

section Axiomatization

set_option warn.sorry false

def hash (b: Bytes): Bytes := sorry
def testPublishable (b: Bytes): Bool := sorry

instance:
  HoareTriplePure
    (hash b)
    (fun tr => b.Invariant tr)
    (fun res tr =>
      res.Invariant tr ∧
      res.label tr = b.label tr
    )
  where
    pf := sorry

def mkRand (len:Nat) : Traceful Bytes := sorry
def sendMessage (b:Bytes) : Traceful Unit := sorry
def receiveMessage (n:Nat) : Traceful Bytes := sorry

abbrev IsKnowableBy (b: Bytes) (l: Label) (tr: ProofTrace): Prop :=
  b.Invariant tr ∧
  (b.label tr).CanFlow l tr.erase

instance:
  HoareTriple
    (pure x: Traceful a)
    (fun _ => True)
    (fun res _ => res = x)
  where
    pf := sorry

instance: HasGhostArgumentType (mkRand len) Label where
  dummy := ()

instance:
  HoareTripleGhost
    (mkRand len)
    lab
    (fun _ => True)
    (fun b tr => IsKnowableBy b lab tr)
  where
    pf := sorry

instance:
  HoareTriple
    (sendMessage b)
    (fun tr => b.Invariant tr)
    (fun _ _ => True)
  where
    pf := sorry

instance:
  HoareTriple
    (receiveMessage n)
    (fun _ => True) (fun b tr => b.Publishable tr)
  where
    pf := sorry

instance:
  HoareTriplePure
    (testPublishable b)
    (fun _ => True) (fun res tr => res → b.Publishable tr)
  where
    pf := sorry

end Axiomatization

def test (b:Bytes) (b2: Bytes): Traceful Bytes := do
  let msg1 ← receiveMessage 0
  let r ← mkRand 32
  let hb := hash b
  sendMessage (hash r)
  sendMessage hb
  sendMessage msg1
  guard (testPublishable b2)
  sendMessage b2
  pure msg1

example:
  HoareTriple
    (test b b2)
    (fun tr => b.Publishable tr)
    (fun res tr => res.Publishable tr)
:= by
  unfold test
  step
  step with ⟨ Label.pub ⟩
  step_intro -- will do proofs on hb later
  hoist
  step
  step
  step_let hb
  step
  step
  step
  step
  step
  grind

-- Test mark_non_monotone (hypothesis h_msg1 must be dropped)

section NonMonotoneHypothesis

section Axiomatization

set_option warn.sorry false

def testNonMonoPre: Traceful Unit := sorry

opaque nonMonotoneProperty (tr: ProofTrace): Prop

instance:
  HoareTriple
    (testNonMonoPre)
    (fun tr => nonMonotoneProperty tr)
    (fun _ _ => True)
  where
    pf := sorry

end Axiomatization

def testNonMono: Traceful Unit := do
  testNonMonoPre
  let msg ← receiveMessage 0
  sendMessage msg

/--
trace: inst✝⁵ : ExecTrace.Def
inst✝⁴ : ProofTrace.Def
inst✝³ : Trace.Invariant.Def
inst✝² : Bytes.Def
inst✝¹ : Bytes.Invariants.Def
inst✝ : Bytes.Invariants.Lawful
tr : ProofTrace
h_inv : Trace.Invariant tr
pre : Step.NonMono (nonMonotoneProperty tr)
⊢ wp
    (do
      testNonMonoPre
      let msg ← receiveMessage 0
      sendMessage msg)
    (fun x x_1 => True) tr
---
trace: case pf_next
inst : ExecTrace.Def
inst_1 : ProofTrace.Def
inst_2 : Trace.Invariant.Def
inst_3 : Bytes.Def
inst_4 : Bytes.Invariants.Def
inst_5 : Bytes.Invariants.Lawful
tr : Trace ProofTrace.Entry
h_inv : tr.Invariant
⊢ wp
    (do
      let msg ← receiveMessage 0
      sendMessage msg)
    (fun x x_1 => True) tr
-/
#guard_msgs in
example:
HoareTriple
  (testNonMono)
  (fun tr => nonMonotoneProperty tr)
  (fun _ _ => True)
:= by
  unfold testNonMono
  fail_if_success step
  apply HoareTriple.mk; intro tr pre h_inv
  fail_if_success step
  mark_non_monotone pre
  trace_state
  step
  trace_state
  step
  step
  grind

end NonMonotoneHypothesis


section AdmitMono

-- TODO: no warning about using `sorry`?
/--  -/
#guard_msgs in
example:
HoareTriple
  (testNonMono)
  (fun tr => nonMonotoneProperty tr)
  (fun _ _ => True)
:= by
  set_option step.admitMono true in
  unfold testNonMono
  step
  step
  step
  grind

end AdmitMono

section UnprovedPrecondition

def testUnprovenPrecondition: Traceful Unit := do
  let msg ← receiveMessage 0
  sendMessage msg
  sendMessage msg

/-- error: unsolved goal in precondition proof -/
#guard_msgs in
example:
HoareTriple
  (testUnprovenPrecondition)
  (fun _ => True)
  (fun _ _ => True)
:= by
  unfold testUnprovenPrecondition
  step
  step
  step by
    exfalso
    simp_all [Bytes.Publishable]
    -- proof is not finished
  grind

end UnprovedPrecondition

section UnifyGhostArgumentType

section Axiomatization

set_option warn.sorry false

def mkRand' (len:Nat) : Traceful Bytes := sorry

instance: HasGhostArgumentType (mkRand' len) ((Bytes → Label) × String) where
  dummy := ()

instance (len: Nat) (lab: Bytes → Label) (usg: String):
  HoareTripleGhost
    (mkRand' len)
    (lab, usg)
    (fun _ => True)
    (fun b tr => IsKnowableBy b (lab b) tr)
  where
    pf := sorry

end Axiomatization

def testUnifyGhostType: Traceful Unit := do
  let b ← mkRand' 32
  sendMessage b

example:
HoareTriple
  (testUnifyGhostType)
  (fun _ => True)
  (fun _ _ => True)
:= by
  unfold testUnifyGhostType
  step with ⟨ fun _ => Label.pub, "" ⟩
  step
  grind

end UnifyGhostArgumentType

section IncrementalCleanup
-- Test that we do not introduce useless hypotheses such as:
-- - x: Unit
-- - h: True

section Axiomatization

set_option warn.sorry false

def weirdUnitFunction: Traceful Unit := sorry

instance:
  HoareTriple
    (weirdUnitFunction)
    (fun _ => True)
    (fun () _ => True)
  where
    pf := sorry

end Axiomatization

def testIncrementalCleanup: Traceful Unit := do
  let b ← receiveMessage 0
  sendMessage b
  sendMessage b
  weirdUnitFunction
  sendMessage b
  sendMessage b

/--
trace: case pf_next
inst : ExecTrace.Def
inst_1 : ProofTrace.Def
inst_2 : Trace.Invariant.Def
inst_3 : Bytes.Def
inst_4 : Bytes.Invariants.Def
inst_5 : Bytes.Invariants.Lawful
tr : Trace ProofTrace.Entry
h : tr.Invariant
b : Bytes
h_b✝ : b.Publishable tr
⊢ True
-/
#guard_msgs in
example:
HoareTriple
  (testIncrementalCleanup)
  (fun _ => True)
  (fun _ _ => True)
:= by
  unfold testIncrementalCleanup
  step
  step
  step
  step
  step
  step
  trace_state
  grind

-- Test that we do not support post-conditions that actually reference the Unit value
-- (we could add support, but why?)

section Axiomatization

set_option warn.sorry false

def weirderUnitFunction: Traceful Unit := sorry

instance:
  HoareTriple
    (weirderUnitFunction)
    (fun _ => True)
    (fun res _ => res = ())
  where
    pf := sorry

end Axiomatization

def testIncrementalCleanup': Traceful Unit := do
  let b ← receiveMessage 0
  sendMessage b
  sendMessage b
  weirderUnitFunction
  sendMessage b
  sendMessage b

/--
trace: case pf_next
inst : ExecTrace.Def
inst_1 : ProofTrace.Def
inst_2 : Trace.Invariant.Def
inst_3 : Bytes.Def
inst_4 : Bytes.Invariants.Def
inst_5 : Bytes.Invariants.Lawful
tr : Trace ProofTrace.Entry
h : tr.Invariant
b : Bytes
h_b✝ : b.Publishable tr
h___r✝ : __r✝ = PUnit.unit
⊢ wp
    (do
      sendMessage b
      sendMessage b)
    (fun x x_1 => True) tr
-/
#guard_msgs in
example:
HoareTriple
  (testIncrementalCleanup')
  (fun _ => True)
  (fun _ _ => True)
:= by
  unfold testIncrementalCleanup'
  step
  step
  step
  step
  trace_state -- unit is not cleared because precondition depends on it
  step
  step
  grind

end IncrementalCleanup

section BrutalCleanup

def testBrutalCleanup (n: Nat): Traceful Unit := do
  let b ← receiveMessage n
  sendMessage b
  sendMessage b

/--
trace: case pf_next
inst : ExecTrace.Def
inst_1 : ProofTrace.Def
inst_2 : Trace.Invariant.Def
inst_3 : Bytes.Def
inst_4 : Bytes.Invariants.Def
inst_5 : Bytes.Invariants.Lawful
n : Nat
tr : Trace ProofTrace.Entry
h : tr.Invariant
a✝ : n + 0 = n
b : Bytes
h_b✝ : b.Publishable tr
⊢ wp (sendMessage b) (fun x x_1 => True) tr
---
trace: case pf_next
inst : ExecTrace.Def
inst_1 : ProofTrace.Def
inst_2 : Trace.Invariant.Def
inst_3 : Bytes.Def
inst_4 : Bytes.Invariants.Def
inst_5 : Bytes.Invariants.Lawful
tr : Trace ProofTrace.Entry
h : tr.Invariant
b : Bytes
h_b✝ : b.Publishable tr
⊢ wp (sendMessage b) (fun x x_1 => True) tr
-/
#guard_msgs in
example (n: Nat):
  HoareTriple
  (testBrutalCleanup n)
  (fun _ => n + 0 = n)
  (fun _ _ => True)
:= by
  unfold testBrutalCleanup
  step
  step
  trace_state
  cleanup
  trace_state
  step
  grind

end BrutalCleanup

section InconsistentContext1

set_option warn.sorry false

example:
  HoareTriple (do
    let msg ← receiveMessage 0
    sendMessage msg
  )
  (fun _ => True)
  (fun _ _ => False)
:= by
  have : False := sorry
  step

end InconsistentContext1

section InconsistentContext2

set_option warn.sorry false

def abort: Traceful Unit := sorry

instance:
  HoareTriple
    (abort)
    (fun _ => True)
    (fun _ _ => False)
  where
    pf := sorry

example:
  HoareTriple (do
    let msg ← receiveMessage 0
    abort
    sendMessage msg
  )
  (fun _ => True)
  (fun _ _ => False)
:= by
  step
  step

end InconsistentContext2

section InconsistentContext3

example:
  HoareTriple (do
    let msg ← receiveMessage 0
    guard False
    sendMessage msg
  )
  (fun _ => True)
  (fun _ _ => False)
:= by
  step
  step

end InconsistentContext3

section InconsistentContext4

example (n: Nat):
  HoareTriple (do
    guard (n = 0)
    guard (n = 1)
    let _ ← receiveMessage 0
  )
  (fun _ => True)
  (fun _ _ => False)
:= by
  step
  step

end InconsistentContext4

end StepTest

