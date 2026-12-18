module

public import DY.Trace.Monad
public meta import DY.Meta.CombineMacro

namespace DY

variable [ExecTrace.Def]

public
structure TransitionSystem where
  Input: Type
  PreCond: Input → ExecTrace → Prop
  step: Input → (Output: Type) × Traceful Output

public
abbrev TransitionSystem.make
  {α β: Type}
  (step: α → Traceful β)
  : TransitionSystem
where
  Input := α
  PreCond _ _ := True
  step x := ⟨ _, step x ⟩

@[expose]
public
def TransitionSystem.combine {α: Type} (configs: α → TransitionSystem): TransitionSystem where
  Input := (x: α) × (configs x).Input
  PreCond := fun ⟨ x, inp ⟩ tr => (configs x).PreCond inp tr
  step := fun ⟨ x, inp ⟩ => (configs x).step inp

public
class TransitionSystem.HasStep (config1: TransitionSystem) (config2: semiOutParam TransitionSystem) where
  inj: config1.Input → config2.Input
  preCond_commutes: ∀ input tr, config1.PreCond input tr = config2.PreCond (inj input) tr
  step_commutes: ∀ input, config1.step input = config2.step (inj input)

public
class TransitionSystem.Has (config1 config2: TransitionSystem) where
  inj: config1.Input → config2.Input
  preCond_commutes: ∀ input tr, config1.PreCond input tr = config2.PreCond (inj input) tr
  step_commutes (config1 config2): ∀ input, config1.step input = config2.step (inj input)

public
instance instTransitionSystemHasItself
  (config: TransitionSystem)
  : TransitionSystem.Has config config
where
  inj x := x
  preCond_commutes input tr := by simp
  step_commutes input := by simp

public
instance instTransitionSystemHasStep
  (config1 config2 config3: TransitionSystem)
  [inst12: TransitionSystem.HasStep config1 config2]
  [inst23: TransitionSystem.Has config2 config3]
  : TransitionSystem.Has config1 config3
where
  inj x := inst23.inj (inst12.inj x)
  preCond_commutes input tr := by simp [inst23.preCond_commutes, inst12.preCond_commutes]
  step_commutes input := by simp [inst23.step_commutes, inst12.step_commutes]

public
instance instTransitionSystemCombineHasStep
  {n: Nat}
  (configs: Fin n → TransitionSystem)
  (id: Fin n)
  : TransitionSystem.HasStep (configs id) (.combine configs)
where
  inj x := ⟨ id, x ⟩
  preCond_commutes input tr := by simp [TransitionSystem.combine]
  step_commutes input := by simp [TransitionSystem.combine]

public
inductive Trace.Reachable (config: TransitionSystem): ExecTrace → Prop where
  | base:
    Trace.Reachable config Trace.empty
  | step:
    {tr: ExecTrace} →
    (input: config.Input) →
    config.PreCond input tr →
    Trace.Reachable config tr →
    Trace.Reachable config (((config.step input).snd).run tr).snd

-- Weakest Precondition
@[expose]
public
def Traceful.PreservesReachabilityFrom
  {a: Type}
  (config: TransitionSystem)
  (f: Traceful a)
  (post: a → ExecTrace → Prop)
  (tr: ExecTrace): Prop
:=
  let (optRes, trOut) := Traceful.run f tr
  Trace.Reachable config trOut ∧
  match optRes with
  | none => True
  | some res => post res trOut

-- Hoare Triple
@[expose]
public
def Traceful.PreservesReachability
  {a: Type}
  (config: TransitionSystem)
  (f: Traceful a)
  (pre: ExecTrace → Prop)
  (post: a → ExecTrace → Prop)
  : Prop
:=
  ∀ tr,
    tr.Reachable config →
    pre tr →
    f.PreservesReachabilityFrom config post tr

public
theorem Traceful.PreservesReachabilityFrom.bind
  {a b: Type}
  (config: TransitionSystem)
  (x: Traceful a) (f: a → Traceful b)
  (postF: b → ExecTrace → Prop)
  (preX: ExecTrace → Prop)
  (postX: a → ExecTrace → Prop)
  (tr: ExecTrace)
  (h_x: x.PreservesReachability config preX postX)
  (h_tr_reachable: tr.Reachable config)
  (h_pre_x: preX tr)
  (h_f: ∀ x':a, ∀ trMid: ExecTrace,
      postX x' trMid →
      trMid.Reachable config →
      tr ≤ trMid →
      (f x').PreservesReachabilityFrom config postF trMid
  )
  : (x >>= f).PreservesReachabilityFrom config postF tr
:= by
  simp_all only [Traceful.PreservesReachability, Traceful.PreservesReachabilityFrom, Traceful.run_bind]
  grind

public
theorem TransitionSystem.preservesReachability_step
  (subConfig config: TransitionSystem)
  [TransitionSystem.Has subConfig config]
  (input: subConfig.Input)
  : (subConfig.step input).snd.PreservesReachability config (subConfig.PreCond input) (fun _ _ => True)
:= by
  dsimp only [Traceful.PreservesReachability, Traceful.PreservesReachabilityFrom]
  intro tr h_reach h_pre
  apply And.intro
  · rewrite [TransitionSystem.Has.step_commutes subConfig config]
    apply Trace.Reachable.step (TransitionSystem.Has.inj input) <;>
    grind [TransitionSystem.Has.preCond_commutes]
  · grind

public
theorem Traceful.PreservesReachabilityFrom.pure
  {α: Type}
  (config: TransitionSystem)
  (x: α)
  (tr: ExecTrace)
  (post: α → ExecTrace → Prop)
  : tr.Reachable config →
    post x tr →
    (pure x: Traceful α).PreservesReachabilityFrom config post tr
:= by
  simp only [Traceful.PreservesReachabilityFrom, Traceful.run_pure]
  grind

public
theorem Traceful.reachable_of_preservesReachability
  {a: Type}
  {config: TransitionSystem}
  {f: Traceful a}
  {pre: ExecTrace → Prop}
  {post: a → ExecTrace → Prop}
  (h: f.PreservesReachability config pre post)
  : pre Trace.empty →
    (f.run Trace.empty).snd.val.Reachable config
:= by
  simp_all [Traceful.PreservesReachability, Traceful.PreservesReachabilityFrom]
  have := h Trace.empty (.base)
  grind

combine% component TransitionSystem := TransitionSystem

namespace Meta.CombineMacro

macro_rules
  | `(command| combine_one% $kind TransitionSystem $_:combine_option* $params:bracketedBinder* from $sources,*) => do
    expectPart ``TransitionSystem kind
    let sources := sources.getElems

    let combined ← combineExplicit params sources {
      name := `transitionSystem
      combineName := ``DY.TransitionSystem.combine
      internalOutTypeStx := fun _ _ => `(term| TransitionSystem)
      outTypeStx := fun _ => `(term| TransitionSystem)
      isTheorem := false
    }

    let hasStep ← mkHasStep params sources <| .makeSimple {
      name := `transitionSystem
      combineName := ``DY.TransitionSystem.combine
      hasStepName := ``DY.TransitionSystem.HasStep
    }

    return Lean.mkNullNode (combined ++ hasStep)

end Meta.CombineMacro

end DY
