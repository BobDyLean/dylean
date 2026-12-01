module

public import DY.Label.Basic
public import DY.Trace.Basic
public import DY.Trace.Invariant

namespace DY

variable [ExecTrace.Def]

public
def Label.pub : Label := {
  IsCorrupt tr := True
}

@[simp, grind .]
public
theorem Label.isCorrupt_pub (tr: ExecTrace): Label.pub.IsCorrupt tr := by
  grind [Label.pub]

@[grind =_]
public
theorem Label.isCorrupt_eq_canFlow_pub (l: Label) (tr: ExecTrace):
  l.IsCorrupt tr = l.CanFlow Label.pub tr
  := by
  grind [Label.CanFlow]

@[grind .]
public
theorem Label.pub_canFlow (l: Label) (tr: ExecTrace): Label.pub.CanFlow l tr := by
  grind [Label.pub, CanFlow]

public
def Label.secret : Label := {
  IsCorrupt tr := False
}

@[simp, grind .]
public
theorem Label.not_isCorrupt_secret (tr: ExecTrace): ¬ Label.secret.IsCorrupt tr := by
  grind [secret]

@[grind .]
public
theorem Label.canFlow_secret (l: Label) (tr: ExecTrace):
  l.CanFlow secret tr
  := by
  grind [Label.CanFlow]

public
def Label.join (l1 l2: Label): Label := {
  IsCorrupt tr := l1.IsCorrupt tr ∨ l2.IsCorrupt tr
}

@[simp, grind =]
public
theorem Label.isCorrupt_join (l1 l2: Label) (tr: ExecTrace):
  (l1.join l2).IsCorrupt tr = (l1.IsCorrupt tr ∨ l2.IsCorrupt tr)
  := by
  grind [join]

public
def Label.meet (l1 l2: Label): Label := {
  IsCorrupt tr := l1.IsCorrupt tr ∧ l2.IsCorrupt tr
}

@[simp, grind =]
public
theorem Label.isCorrupt_meet (l1 l2: Label) (tr: ExecTrace):
  (l1.meet l2).IsCorrupt tr = (l1.IsCorrupt tr ∧ l2.IsCorrupt tr)
  := by
  grind [meet]

@[grind =]
public
theorem Label.meet_canFlow (l1: Label) (l2: Label) (l3: Label) (tr: ExecTrace):
  (l1.meet l2).CanFlow l3 tr = (l1.CanFlow l3 tr ∧ l2.CanFlow l3 tr)
  := by
  grind [CanFlow]

@[grind =]
public
theorem Label.canFlow_join (l1: Label) (l2: Label) (l3: Label) (tr: ExecTrace):
  l1.CanFlow (l2.join l3) tr = (l1.CanFlow l2 tr ∧ l1.CanFlow l3 tr)
  := by
  grind [CanFlow]

@[grind .]
public
theorem Label.join_canFlow_left (l1: Label) (l2: Label) (tr: ExecTrace):
  (l1.join l2).CanFlow l1 tr
  := by
  have := canFlow_join (l1.join l2) l1 l2 tr
  grind

@[grind .]
public
theorem Label.join_canFlow_right (l1: Label) (l2: Label) (tr: ExecTrace):
  (l1.join l2).CanFlow l2 tr
  := by
  have := canFlow_join (l1.join l2) l1 l2 tr
  grind

@[grind =]
public
theorem Label.pub_join (l: Label): Label.join Label.pub l = Label.pub := by
  ext
  grind

@[grind =]
public
theorem Label.join_pub (l: Label): Label.join l Label.pub = Label.pub := by
  ext
  grind

public
theorem Label.join_comm (l1 l2: Label): Label.join l1 l2 = Label.join l2 l1 := by
  ext
  grind

grind_pattern Label.join_comm => Label.join l1 l2, Label.join l2 l1

end DY
