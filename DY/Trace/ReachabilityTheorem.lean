module

public import DY.Trace.Reachability
public import DY.Trace.Invariant
public import DY.Trace.Manipulation
import all DY.Trace.Reachability
import all DY.Trace.Invariant
public meta import DY.Meta.CombineMacro

namespace DY

variable [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]

public
class Trace.invariant_of_reachable.Part (config: TransitionSystem) where
  pf:
    ∀ input,
      HoareTriple
        (config.step input).snd
        (fun tr => config.PreCond input tr.erase)
        (fun _ _ => True)

public
instance
  {α: Type}
  (configs: α → TransitionSystem)
  [insts: ∀ id, Trace.invariant_of_reachable.Part (configs id)]
  : Trace.invariant_of_reachable.Part (.combine configs)
where
  pf := fun ⟨ id, x ⟩ =>
    (insts id).pf x

public
theorem Trace.invariant_of_reachable
  (config: TransitionSystem)
  [inst: Trace.invariant_of_reachable.Part config]
  (trExec: ExecTrace)
  : trExec.Reachable config →
    ∃ trProof: ProofTrace,
      trProof.erase = trExec ∧
      trProof.Invariant
:= by
  intro h_reach
  induction h_reach
  · exists Trace.empty
    simp [Trace.erase_empty, Trace.invariant_empty]
  rename_i input h_pre h_reach ih
  obtain ⟨ trProofMid, _, _ ⟩ := ih
  have h_wp := (inst.pf input).pf trProofMid (by simp_all) (by simp_all)
  dsimp only [wp] at h_wp
  obtain ⟨ trProofEnd, h_wp ⟩ := h_wp
  exists trProofEnd
  grind

public
theorem Trace.forall_reachable_of_forall_invariant
  {config: TransitionSystem}
  [inst: Trace.invariant_of_reachable.Part config]
  {p: ExecTrace → Prop}
  : (
      ∀ trProof: ProofTrace,
        trProof.Invariant →
        p trProof.erase
    ) → (
      ∀ trExec: ExecTrace,
        trExec.Reachable config →
        p trExec
    )
:= by
  intro h trExec h_reach
  grind [Trace.invariant_of_reachable config trExec h_reach]

combine% component Trace.invariant_of_reachable := Trace.invariant_of_reachable

namespace Meta.CombineMacro

macro_rules
  | `(command| combine_one% $kind Trace.invariant_of_reachable $_:combine_option* $params:bracketedBinder* from $sources,*) => do
    expectPart ``Trace.invariant_of_reachable kind
    let sources := sources.getElems

    let combined ← combineTypeclass params sources  <| .makeSimple {
      refereeName := `transitionSystem
      combineName := ``DY.TransitionSystem.combine
      outTypeName := ``DY.Trace.invariant_of_reachable.Part
    }

    return Lean.mkNullNode (combined)

end Meta.CombineMacro

end DY
