module

/-!
# Knaster-Tarski fixpoint theorem

This module formalizes Knaster-Tarski fixpoint theorem
(more specifically, the existence of least fixpoint)
https://en.wikipedia.org/wiki/Knaster%E2%80%93Tarski_theorem
-/

namespace DY.Fixpoint

public
abbrev Set (α: Type u) := α → Prop

-- we keep this instance private
local
instance: HasSubset (Set α) where
  Subset set1 set2 :=
    ∀ x, set1 x → set2 x

@[expose]
public
def Monotone {α: Type u} (f: Set α → Set α): Prop :=
  ∀ set1 set2: Set α,
    (∀ x, set1 x → set2 x) →
    (∀ x, f set1 x → f set2 x)

theorem monotone_iff
  {α: Type u}
  (f: Set α → Set α)
  : Monotone f = (∀ set1 set2, set1 ⊆ set2 → f set1 ⊆ f set2)
:= rfl

@[expose]
public
def combine {α: Type u} {Id: Type} (fs: Id → (Set α → Set α)) (set: Set α): Set α :=
  fun x => ∃ id, fs id set x

public
theorem combine_monotone
  {α: Type u}
  {Id: Type}
  (fs: Id → (Set α → Set α))
  (h_fs: ∀ id, Monotone (fs id))
  : Monotone (combine fs)
  := by
    intro s1 s2 h_subset x ⟨ id, _ ⟩
    simp_all only [Monotone, combine]
    exists id
    grind

public
def lfp {α: Type u} (f: Set α → Set α): Set α :=
  fun x =>
    ∀ s: Set α, f s ⊆ s → s x

public
theorem lfp_fix
  {α: Type u}
  (f: Set α → Set α)
  (h_mono: Monotone f)
  : f (lfp f) = lfp f
:= by
  let D: Set α → Prop := fun s => f s ⊆ s
  let l: Set α := fun x => ∀ s, D s → s x
  have: ∀ s, D s → D (f s) := by grind [monotone_iff]
  have: ∀ s, D s → l ⊆ s := by
    dsimp only [lfp, Subset, D]
    intro s h1 h2 h3
    exact h3 s h1
  have: ∀ s, D s → f l ⊆ s := by
    intro s h
    have: f s ⊆ s := by grind
    have: l ⊆ s := by grind
    have: f l ⊆ f s := by grind [monotone_iff]
    simp_all [Subset]
  have: f l ⊆ l := by
    subst D l
    simp_all [Subset]
  have: D l := by grind
  have: D (f l) := by grind
  simp_all [Subset]
  unfold lfp
  grind

public
theorem lfp_le
  {α: Type u}
  (f: Set α → Set α)
  (_: Monotone f)
  (set: Set α)
  :
  (∀ x, f set x → set x) →
  (∀ x, lfp f x → set x)
:= by
  simp_all [monotone_iff, Subset, lfp]

end DY.Fixpoint
