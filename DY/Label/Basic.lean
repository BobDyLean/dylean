module

public import DY.Trace.Basic
meta import DY.Trace.Grind

namespace DY

variable [ExecTrace.Def]

public
structure Label [ExecTrace.Def] where
  IsCorrupt: ExecTrace → Prop
  isCorrupt_mono:
    ∀ tr1 tr2, tr1 ≤ tr2 → IsCorrupt tr1 → IsCorrupt tr2
    := by grind

attribute [grind→, grind_mono→] Label.isCorrupt_mono

@[ext]
public
theorem Label.ext
  (l1 l2: Label)
  : (∀ tr: ExecTrace, l1.IsCorrupt tr = l2.IsCorrupt tr) →
  l1 = l2
  := by
    cases l1
    cases l2
    simp
    grind

@[expose]
public
def Label.CanFlow (l1: Label) (l2: Label) (tr: ExecTrace): Prop :=
  ∀ trLater,
    tr ≤ trLater →
    l2.IsCorrupt trLater → l1.IsCorrupt trLater

@[grind→, grind_mono→]
public
theorem Label.CanFlow.mono (l1: Label) (l2: Label) (tr1 tr2: ExecTrace):
  tr1 ≤ tr2 →
  l1.CanFlow l2 tr1 →
  l1.CanFlow l2 tr2
  := by
    unfold Label.CanFlow
    grind [Trace.le_trans]

@[grind .]
public
theorem Label.canFlow_refl (l: Label) (tr: ExecTrace):
  l.CanFlow l tr
  := by
    unfold Label.CanFlow
    grind

-- @[grind]
public
theorem Label.canFlow_trans (l1: Label) (l2: Label) (l3: Label) (tr: ExecTrace):
  l1.CanFlow l2 tr →
  l2.CanFlow l3 tr →
  l1.CanFlow l3 tr
  := by
    unfold Label.CanFlow
    grind

public
abbrev Label.Equivalent (l1: Label) (l2: Label) (tr: ExecTrace): Prop :=
  l1.CanFlow l2 tr ∧
  l2.CanFlow l1 tr

end DY
