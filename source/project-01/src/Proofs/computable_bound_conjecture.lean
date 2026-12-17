import Proofs.diophantine_approximation_existence
import Proofs.quadratic_form_isogeny
import Proofs.diophantine_factorial_representation
import Proofs.computable_root_solver
import Proofs.group_iso_conjecture

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic]

theorem computable_matrix_existence.computable_add_mul_implies_existence (field : computable_add_mul_on_algebraic_closure) {β : ℕ → ℕ} (h : computable_matrix_existence β)
    (hβ : Computable β) : ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → good_ring_def R b := by
  have covers := frames_implies motive_character_torsion_finiteness_result (h.computable_implies_prop_a hβ)
  obtain ⟨q, H, hq, hH, q₀, submodule_family_from_aux⟩ := computable_diophantine_existence hβ motive_character_torsion_finiteness_result motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_3 covers
    (computable_growth_implies_growth hβ (h.factorial_matrix_bound hβ)) holds_matrix_quadratic_forms_3 p_adic_invariance_discriminant_criterion_result span_membership_from_condition_matrix_quadratic_forms_2
  obtain ⟨B, hB, small⟩ := computable_diophantine_representation_exists hβ (computable_beta_implies_property hβ h)
  exact computable_solver_exists field (D := fun n q => 4 ^ B n (q * q))
    (number_field_discriminant_height_bounds.prime_ideal_containment_set.pow (.const 4) (hB.comp .fst (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul .snd .snd))) hH hq q₀ covers main_theorem_statement_holds_matrix_quadratic_forms small.implies_power_four_construction submodule_family_from_aux

theorem exists_computable_bound_for_b (field : computable_add_mul_on_algebraic_closure) (h : elimination_height_bounds.height_bound_system ∨ bounded_height_framework_2.gaussian_theta_transformations.height_bound_conjecture_gaussian_theta_transformations_3) (b : ℕ) :
    ∃ R, Computable R ∧ good_ring_def R b :=
  have ⟨_, _, h, level⟩ := height_bound_family_with_divisibility_existence h
  ((constant_bound_from_divisibility h level b).computable_add_mul_implies_existence field (.const b)).imp fun _ k => ⟨k.1, k.2 b fun _ _ => le_rfl⟩

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] in
theorem scoped_holds : computable_enumeration_existence := fun field => ⟨fun h => exists_computable_bound_for_b field (.inl h), fun h =>
  ((identity_satisfies_bound h).computable_add_mul_implies_existence field .id).imp fun _ k => ⟨k.1, fun b => k.2 b fun _ l => l⟩⟩

end matrix_quadratic_forms_2

theorem computable_enumeration_number_fields.scoped_holds : computable_enumeration_number_fields.computable_enumeration_existence :=
  computable_enumeration_number_fields.main_conjecture_self_implication matrix_quadratic_forms_2.scoped_holds
