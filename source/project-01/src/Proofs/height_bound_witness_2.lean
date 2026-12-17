import Proofs.matrix_integral_factorization
import Proofs.idempotent_factorization
import Proofs.matrix_quadratic_forms_7
import Proofs.computable_covering_pair
import Proofs.gaussian_theta_height_bound

namespace matrix_quadratic_forms_2

open Height Module

theorem height_bound_family_with_divisibility_existence (h : elimination_height_bounds.height_bound_system ∨ bounded_height_framework_2.gaussian_theta_transformations.height_bound_conjecture_gaussian_theta_transformations_3) :
    ∃ M C, height_bound_family M C ∧ ∀ g, bounding_constant_definition g ∣ M g := by
  rcases h with ⟨e, _, h⟩ | h
  · exact ⟨_, _, enumeration_satisfies_coverage h, second_factor_divides_scaled_enumeration e⟩
  choose M hM h using fun g => h g 1 one_pos
  have ne (g) : 8 * bounding_constant_definition g * M g ≠ 0 := mul_ne_zero (by unfold bounding_constant_definition; positivity) (hM g).ne'
  choose C hC using fun g => h g _ (ne g).bot_lt (dvd_mul_left _ _)
  refine ⟨_, fun g d => g + 1 + ⌈C g d⌉₊, fun g => ⟨ne g, (dvd_mul_right _ _).mul_right _, fun L _ _ z => ?_⟩,
    fun g => (dvd_mul_left _ _).mul_right _⟩
  obtain ⟨y, hy, e⟩ := z.exists_same_logheight_preimage (ne g)
  have := e ▸ (hC g _ _ z.symm_implies L _ y rfl hy).trans (add_le_add_right (Nat.le_ceil _) _)
  have l : 0 ≤ Real.log |(NumberField.discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  push_cast
  nlinarith [logHeight_nonneg z.y, mul_nonneg ⌈C g (finrank ℚ L)⌉₊.cast_nonneg l, g.cast_nonneg (α := ℝ)]

theorem computable_witness_conjunction_from_disjunction (h : elimination_height_bounds.height_bound_system ∨ bounded_height_framework_2.gaussian_theta_transformations.height_bound_conjecture_gaussian_theta_transformations_3) : computable_witness_existence ∧ bounded_finite_subgroup_witness :=
  have ⟨_, _, h, level⟩ := height_bound_family_with_divisibility_existence h
  have k := main_result_wrapper_matrix_quadratic_forms computable_lattice_containment_bound_holds matrix_condition_transfer h level
  ⟨k, predicate_implication_matrix_quadratic_forms k⟩

end matrix_quadratic_forms_2
