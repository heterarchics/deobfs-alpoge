module
public import Proofs.squarefree_gap_density_6

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

open diophantine_approximation_height_bounds

namespace fibonacci_basic_properties

theorem euler_phi_positive_via_radical (m : ℕ) : 0 < radical_diophantine_approximation_height_bounds m :=
  Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp

theorem submultiplicative_valuation_height_bounds_5_2 (a b : ℕ) : radical_diophantine_approximation_height_bounds (a * b) ≤ radical_diophantine_approximation_height_bounds a * radical_diophantine_approximation_height_bounds b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Nat.le_mul_of_pos_right (radical_diophantine_approximation_height_bounds 0) (euler_phi_positive_via_radical b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simpa using Nat.le_mul_of_pos_left (radical_diophantine_approximation_height_bounds 0) (euler_phi_positive_via_radical a)
  unfold radical_diophantine_approximation_height_bounds
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ hp =>
    Nat.pos_of_mem_primeFactors (Finset.mem_inter.mp hp).1)

end fibonacci_basic_properties

theorem product_bound_valuation_height_bounds_5 : fibonacci_basic_properties := by
  intro s f
  induction s using Finset.induction_on with
  | empty => simp [radical_diophantine_approximation_height_bounds]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (fibonacci_basic_properties.submultiplicative_valuation_height_bounds_5_2 _ _).trans (Nat.mul_le_mul_left _ ih)

end bounded_height_framework.squarefree_gap_density
