module

namespace DY

public
theorem forall_nat_eq_forall_fin_of_ge {P: Nat → Prop} (n: Nat) (h: ∀ i, n ≤ i → P i): (∀ i: Nat, P i) = (∀ i: Fin n, P i.val) := by
  simp only [eq_iff_iff]
  constructor
  · grind
  · intro h i
    by_cases n ≤ i
    · grind
    · exact h ⟨ i, by grind ⟩

end DY
