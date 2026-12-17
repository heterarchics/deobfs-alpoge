import Proofs.parameter_relation_monotone

set_option autoImplicit false

namespace good_triples_height
open theta_series_lie_algebra

def holds_for_all_matrices (k g : ℕ) (P : ℕ → Prop) : Prop := ∀ M, OpSubgroupStructure k g M → P M
def holds_for_all_groups (k : ℕ) (P : ∀ (g r M : ℕ) (𝔲 : Sub r), cell_lifting_data g r M 𝔲 → Prop) : Prop :=
  ∀ g, holds_for_all_matrices k g fun M => ∀ r 𝔲 D, P g r M 𝔲 D

variable {k g : ℕ} {P Q : ℕ → Prop}
theorem holds_for_all_matrices.tower_le_prod (h : holds_for_all_matrices k g P) (h' : holds_for_all_matrices k g Q) : holds_for_all_matrices k g fun M => P M ∧ Q M := fun M l => ⟨h M l, h' M l⟩
theorem holds_for_all_matrices.mono (h : holds_for_all_matrices k g P) (h' : ∀ M, 0 < M → P M → Q M) : holds_for_all_matrices k g Q := fun M l => h' M l.1 (h M l)
theorem holds_for_all_matrices.up (h : holds_for_all_matrices k g P) : holds_for_all_matrices (k + 1) g P := fun M l => h M (l.mono (Nat.le_succ k) le_rfl)
theorem holds_for_all_matrices.doubling (h : holds_for_all_matrices k (g + g) P) : holds_for_all_matrices (k + 1) g P := fun M l => h M l.doubling

end good_triples_height

section
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open good_triples_height (holds_for_all_matrices holds_for_all_groups)

def existence_of_cover (infinite_place_coefficient_data : ℕ) : Prop := ∀ g, holds_for_all_matrices infinite_place_coefficient_data g fun M => ∃ c 𝒯, good_function_structure_probabilistic_independence_bounds g M c 𝒯

end theta_series_lie_algebra
end
end

section
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open good_triples_height (holds_for_all_matrices holds_for_all_groups)

def existence_of_symmetric_decomposition_theta_series_lie_algebra (infinite_place_coefficient_data : ℕ) : Prop := ∀ g, holds_for_all_matrices infinite_place_coefficient_data g fun M => ∀ r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → Nonempty (cell_lifting_data g r M 𝔲)

end theta_series_lie_algebra
end
end

section
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open good_triples_height (holds_for_all_matrices holds_for_all_groups)

def spectral_and_dimension_conditions (infinite_place_coefficient_data : ℕ) : Prop := holds_for_all_groups infinite_place_coefficient_data fun g r M 𝔲 D => F.Spec (extended_siegel_domain g r) D.θ D.is_toric_image_set D.closure_transfer_across_spans D.bound_predicate (ex (1 / (2 * M ^ 2))) ∧
  ∀ 𝔥 T, good_sequence_properties 𝔥 T → pair_well_formed g 𝔲 ≤ 𝔥 →
    F.dim (extended_siegel_domain g r) D.theta_specialization (jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T)) + Module.finrank ℚ 𝔲 = product_height 𝔥 T

end theta_series_lie_algebra
end
end

section
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open good_triples_height (holds_for_all_matrices holds_for_all_groups)

def condition_multivariate_polynomial_vanishing (infinite_place_coefficient_data : ℕ) : Prop := ∀ g, holds_for_all_matrices infinite_place_coefficient_data g fun M => ∀ r (𝔮 𝔟 h_lie_subalgebra : Lie (g + r)) theta_series_sub (a a' : triplet_structure (g + r)), lie_algebra_extension_property 𝔮 𝔟 h_lie_subalgebra theta_series_sub → good_sequence_properties 𝔮 a →
  a' ∈ shifted_set 𝔟 a → good_sequence_properties h_lie_subalgebra a' →
    (∀ 𝔲 (D : cell_lifting_data g r M 𝔲) (D₁ : cell_lifting_data g r M theta_series_sub), pair_well_formed g 𝔲 ≤ 𝔟 → algebraic_dependence_over_subfield_theta_series_lie_algebra F.algebraic_closure_Q_in_C (D.θ a) (D₁.θ a')) ∧
    ∃ 𝒬 : Finset (MvPolynomial (coefficient_sum_type g r M × coefficient_sum_type g r M) ℂ), (∀ P ∈ 𝒬, (∀ m, P.coeff m ∈ F.algebraic_closure_Q_in_C) ∧ ∃ k, P.IsHomogeneous k) ∧
      ∀ p ∈ extended_siegel_domain g r, ∀ p' ∈ extended_siegel_domain g r, (∀ P ∈ 𝒬, eval (fun k => co M p k.1 * co M p' k.2) P = 0) ↔
        ∃ γ ∈ star_preserves_lie_bracket g r M, ∃ γ' ∈ star_preserves_lie_bracket g r M, good_sequence_properties 𝔮 (multiplicative_action_instance γ.1 p) ∧ good_sequence_properties h_lie_subalgebra (multiplicative_action_instance γ'.1 p') ∧ multiplicative_action_instance γ'.1 p' ∈ shifted_set 𝔟 (multiplicative_action_instance γ.1 p)

end theta_series_lie_algebra
end
end

section
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open good_triples_height (holds_for_all_matrices holds_for_all_groups)

def condition_analytic_nonvanishing_bound (infinite_place_coefficient_data : ℕ) : Prop := ∀ g, holds_for_all_matrices infinite_place_coefficient_data g fun M => ∀ r (T : ℂ → triplet_structure (g + r)) (c₀ : coefficient_sum_type g r M), analytic_matrix_path_property T →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, co M (T t) c₀ ≠ 0) →
  ∃ 𝔩, compatible_tau_lie 𝔩 (T 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ shifted_set 𝔩 (T 0)) ∧
    ∀ a b, is_algebraically_dependent a (matrix_eq_entrywise T) → is_algebraically_dependent b (fun t => F.proportional_entries_from (co M) c₀ (T t)) → product_height 𝔩 (T 0) + 1 ≤ a + b

end theta_series_lie_algebra
end
end

section
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open good_triples_height (holds_for_all_matrices holds_for_all_groups)

def condition_lie_ideal_decomposition (infinite_place_coefficient_data : ℕ) : Prop := ∀ g, holds_for_all_matrices infinite_place_coefficient_data g fun M => ∀ r (W : Set (triplet_structure (g + r))), F.is_irreducible_component_irreducible_component_dimension_3 (extended_siegel_domain g r) (F.theta_specialization (co M)) W →
  ∃ (B : Set (triplet_structure (g + r))) (h : triplet_structure (g + r) → ℂ) (𝔩 : Lie (g + r)), B ⊆ W ∧ h ∈ F.theta_specialization (co M) ∧ (∃ T ∈ W, h T ≠ 0) ∧
    (∀ T ∈ W, h T ≠ 0 → T ∈ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) B) ∧
    (∀ T ∈ B, compatible_tau_lie 𝔩 T ∧ B ⊆ shifted_set 𝔩 T ∧ ∀ coset_elem, B ⊆ shifted_set coset_elem T → 𝔩 ≤ coset_elem) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → multiplicative_submultiplicative (g + r)),
      (∀ i, γ i ∈ star_preserves_lie_bracket g r M ∧ ∀ T ∈ B, multiplicative_action_instance (γ i).1 T ∈ B) ∧ ∀ Y, is_block_upper_triangular Y →
        A * Y - Y * A = ∑ i, c i • (omega_is_good (γ i).1 * Y * omega_is_good (γ i)⁻¹.1 - Y)

end theta_series_lie_algebra
end
end

section
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open good_triples_height (holds_for_all_matrices holds_for_all_groups)

def condition_derivative_vanishing_criterion (infinite_place_coefficient_data : ℕ) : Prop := holds_for_all_groups infinite_place_coefficient_data fun g r M 𝔲 D => ∀ V (Z : poly_degree_bound_structure g r M 𝔲) (T : ℂ → triplet_structure (g + r)), F.ring_like_structure_on_relation (extended_siegel_domain g r) D.theta_specialization V →
  analytic_matrix_path_property T → T 0 ∈ Z.main_hypotheses_bundle_automorphic_transfer_framework_2 → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V ∩ Z.Z) → (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) →
  (∀ 𝔩, compatible_tau_lie 𝔩 (T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ shifted_set 𝔩 (T 0)) →
    is_algebraically_dependent (1 + product_height (𝔩 ⊓ combined_lie_algebra 𝔲 (T 0)) (T 0)) (matrix_eq_entrywise T)) → D.level_relation V (T 0)

end theta_series_lie_algebra
end
end

section
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open good_triples_height (holds_for_all_matrices holds_for_all_groups)

def condition_group_action_invariance (infinite_place_coefficient_data : ℕ) : Prop := holds_for_all_groups infinite_place_coefficient_data fun g r _ _ D => ∀ V, F.ring_like_structure_on_relation (extended_siegel_domain g r) D.theta_specialization V → ∀ p ∈ extended_siegel_domain g r,
  (∀ p' ∈ extended_siegel_domain g r, valid_params_probabilistic_independence_bounds (D.θ p) (D.θ p') → D.closure_transfer_across_spans p' = D.closure_transfer_across_spans p ∧ (D.level_relation V p' → D.level_relation V p)) ∧
  ∀ γ, fixes_low_vectors γ → F.ring_like_structure_on_relation (extended_siegel_domain g r) D.theta_specialization (multiplicative_action_instance γ.1 '' V) ∧ D.closure_transfer_across_spans (multiplicative_action_instance γ.1 p) = multiplicative_action_instance γ.1 '' D.closure_transfer_across_spans p ∧
    (D.level_relation (multiplicative_action_instance γ.1 '' V) (multiplicative_action_instance γ.1 p) → D.level_relation V p)

end theta_series_lie_algebra
end
end

section
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open good_triples_height (holds_for_all_matrices holds_for_all_groups)

def condition_constant_order_vanishing (infinite_place_coefficient_data : ℕ) : Prop := holds_for_all_groups infinite_place_coefficient_data fun g r _ 𝔲 D => ∀ V (T : ℂ → triplet_structure (g + r)), F.ring_like_structure_on_relation (extended_siegel_domain g r) D.theta_specialization V → analytic_matrix_path_property T →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → is_algebraically_dependent 1 (matrix_eq_entrywise T) →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ∉ shifted_set (pair_well_formed g 𝔲) (T 0)) → D.level_relation V (T 0)

end theta_series_lie_algebra
end
end

section
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex matrix_quadratic_form_bounds NumberField Filter Topology IsDedekindDomain
open Real (posLog)
variable {g : ℕ}
open good_triples_height (holds_for_all_matrices holds_for_all_groups)

def condition_valuation_and_root_space_property (infinite_place_coefficient_data : ℕ) : Prop := holds_for_all_groups infinite_place_coefficient_data fun g r M 𝔲 D => (∀ T ∈ extended_siegel_domain g r, ∀ (k : vector_field_and_frame_conditions) (e : coefficient_sum_type g r M → ℤ), epsilon_M M ∈ k →
    (∀ i, scaling_factor_existence (D.θ T) i ∈ k) → ∑ j, e j = 0 → (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (mod_p_map S) = 0) →
      ∏ j, theta_series_lie_algebra.co M T j ^ e j ∈ k) ∧
  ∀ i i', (∃ T ∈ extended_siegel_domain g r, D.θ T i * D.θ T i' ≠ 0) → ∑ j, D.α i j = ∑ j, D.α i' j ∧
    ∀ S ∈ 𝔲, ∑ j, ((D.α i j : ℚ) - D.α i' j) * j.1.elim 0 (mod_p_map S) = 0

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
end
end

