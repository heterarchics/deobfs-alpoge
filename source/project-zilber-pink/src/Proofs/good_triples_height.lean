import Proofs.iterated_power_tower
import Proofs.lie_slice_approximation
import Proofs.theta_series_local_chart
import Proofs.germ_ideal_height_bounds

set_option autoImplicit false
noncomputable section
namespace good_triples_height
open matrix_quadratic_form_bounds theta_series_lie_algebra Matrix Complex MvPolynomial
open approximation_growth_bounds (growth_param_conditions E iterated_power_tower_bounded_height_finiteness)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions ht normalized_log_discriminant_height_bounds_and_theta_series_approximation p_adic_condition inner_derivation_mod scaling_factor_existence family_of_points seminorm_structure local_section_membership_in_twisted toroidal_decomposition_data lie_algebra_approximation_property exists_nontrivial_section_with_bound automorphic_data_structure_automorphic_equivariance_bounds poly_size_bound)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def OpSubgroupStructure (k g M : ℕ) : Prop := 0 < M ∧ (E k (g + 65536)).factorial ∣ M
structure good_triples_structure (g M b : ℕ) : Prop where
  pure : approximation_growth_bounds.full_hypothesis_bundle_approximation_growth_bounds g M b ∧ approximation_growth_bounds.alternative_bound_or_subalgebra g M b
  good : theta_series_lie_algebra.good_function_structure_probabilistic_independence_bounds g M (1 / N.truncated_composition_in_kernel g) (all_valid_partitions_finset g M)
  low : ∀ τ : triplet_structure g, hermite_reduction_conditions (1 / N.truncated_composition_in_kernel g) τ → ∀ y, Real.exp (-(b * (1 + sum_of_diagonal_imaginary_parts τ))) ≤ ‖box_sum_over_finite_set M τ y‖ ∧ ‖box_sum_over_finite_set M τ y‖ ≤ b
  rel : ∀ (f : Option (good_uniformization_hypotheses.finset_inr_univ g) → separating_model_data g M) (c : Fin (g + 2) → separating_model_data g M), ∃ P : MvPolynomial (Option (good_uniformization_hypotheses.finset_inr_univ g) ⊕ Fin (g + 2)) ℤ,
    P ≠ 0 ∧ linear_recurrence_and_polynomial_bounds.integer_matrix_properties P b (2 ^ b) ∧ ∀ τ ∈ symm_implies g, ∀ (z : Fin g → ℂ) (s s' : ℂ),
      aeval (Sum.elim (fun i => s * rational_theta_series M τ (f i)) fun j => s' * poly_size_bound M τ (c j) z) P = 0
def main_prop_statement_good_triples_height : Prop := ∀ g M, OpSubgroupStructure 6 g M → good_triples_structure g M (E 95 M)
def size_bound_condition_good_triples_height (g r M R : ℕ) : Prop := E 95 M ≤ R ∧ g + r ≤ R
def parameter_size_constraints_complexity_degree_bounds {M : ℕ} {𝔲 : Sub r} (D : cell_lifting_data g r M 𝔲) (R : ℕ) : Prop :=
  size_bound_condition_good_triples_height g r M R ∧ D.n ≤ R ∧ (∀ i, (D.α i).degree ≤ R) ∧ bounded_rational_submodule 𝔲 R
def universal_property_scheme_good_triples_height (k : ℕ) (P : ∀ (g r M : ℕ) (𝔲 : Sub r), cell_lifting_data g r M 𝔲 → ℕ → Prop) : Prop :=
  ∀ g M, OpSubgroupStructure k g M → ∀ r 𝔲 D R, parameter_size_constraints_complexity_degree_bounds D R → P g r M 𝔲 D R

def is_compatible_galois_descent_and_valuation_bounds {ι : Type} [Fintype ι] (x : ι → ℂ) (d : ℕ) (t : ℝ) : Prop := ∃ (k : vector_field_and_frame_conditions) (_ : NumberField k) (y : ι → k),
  Module.finrank ℚ k ≤ d ∧ (∀ i, (y i : ℂ) = x i) ∧ ht y ≤ t
def valuation_matrix_data {μ κ : Type} (R : ℕ) (𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)) : Prop :=
  ∀ F ∈ 𝒢, linear_recurrence_and_polynomial_bounds.integer_matrix_properties F R (2 ^ R) ∧ ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k
def approximation_structure_probabilistic_independence_bounds {A μ κ : Type} (X : Set A) (θ : A → κ → ℂ) (𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)) (a : μ → ℂ) : Set A :=
  {p ∈ X | ∀ F ∈ 𝒢, aeval (Sum.elim a (θ p)) F = 0}
def parametric_algebraic_dependence {A κ : Type} (θ : A → κ → ℂ) (w ω : ℕ) (W : Set A) : Prop := ∀ c : Fin (w + 2) → κ,
  ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ approximation_growth_bounds.complex_structure_matrix Set.univ ω P ∧ ∀ p ∈ W, eval (θ p ∘ c) P = 0

def bounded_prime_ideal {σ : Type} (R : ℕ) (S : σ → ℂ) (q : Ideal (MvPolynomial σ ℂ)) : Prop := q.IsPrime ∧ (∀ P ∈ q, eval S P = 0) ∧
  ∀ f : MvPolynomial σ ℤ, linear_recurrence_and_polynomial_bounds.integer_matrix_properties f R (2 ^ R) → aeval S f = 0 → map (Int.castRingHom ℂ) f ∈ q
def ideal_extension_sum : Prop := ∀ (α β : Type) [Fintype α] [Fintype β] (R : ℕ), growth_param_conditions R → Fintype.card α ≤ R → Fintype.card β ≤ R →
  ∀ (a : α → ℂ) (b : β → ℂ) q', bounded_prime_ideal (E 2 R) a q' → ∃ q, bounded_prime_ideal R (Sum.elim a b) q ∧ ∀ P, rename Sum.inl P ∈ q ↔ P ∈ q'
def def_conjecture_hypothesis_coercions_4 : Prop := ∀ (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ] (R : ℕ), growth_param_conditions R → Fintype.card α ≤ R →
  Fintype.card β ≤ R → Fintype.card γ ≤ R → ∀ (a : α → ℂ) (b : β → ℂ) (e : γ → β) d (H : ℝ), is_compatible_galois_descent_and_valuation_bounds a d H →
  (∀ q, bounded_prime_ideal R (Sum.elim a b) q → (∀ i, X (.inl i) - C (a i) ∈ q) → ∀ j, X (.inr (e j)) - C (b (e j)) ∈ q) →
    is_compatible_galois_descent_and_valuation_bounds (Sum.elim a (b ∘ e)) (E 4 R * d) (E 4 R * (H + 1))
def finite_ideal_generator_completeness_good_triples_height : Prop := ∀ g M, OpSubgroupStructure 6 g M → ∀ r R, size_bound_condition_good_triples_height g r M R → ∀ c₀ : coefficient_sum_type g r M, ∃ 𝓔 : Finset (MvPolynomial (Option (coefficient_sum_type g r M)) ℤ),
  (∀ f ∈ 𝓔, linear_recurrence_and_polynomial_bounds.integer_matrix_properties f (E 9 R) (2 ^ E 9 R) ∧ ∀ T ∈ extended_siegel_domain g r, theta_series_lie_algebra.co M T c₀ ≠ 0 →
    aeval (fun o : Option (coefficient_sum_type g r M) => o.elim (height_bounds_and_theta_series_approximation.epsilon_M M) (F.proportional_entries_from (theta_series_lie_algebra.co M) c₀ T)) f = 0) ∧
  ∀ x : coefficient_sum_type g r M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (coefficient_sum_type g r M) => o.elim (height_bounds_and_theta_series_approximation.epsilon_M M) x) f = 0) → bounded_prime_predicate (all_valid_partitions_finset g M) x →
    ∃ T ∈ extended_siegel_domain g r, theta_series_lie_algebra.co M T c₀ ≠ 0 ∧ F.proportional_entries_from (theta_series_lie_algebra.co M) c₀ T = x

def is_bounded_matrix (T : triplet_structure (g + r)) : Prop := T ∈ extended_siegel_domain g r ∧ N.reduced_triangular_form_membership (delta_i T) ∧ (∀ i j, |abs_ev T i j| ≤ 1) ∧ ∀ i j, |(at_5 T i j).re| ≤ 1
def witt_congruence_pair (b : ℕ) (T : triplet_structure (g + r)) : Prop := T ∈ extended_siegel_domain g r ∧ ∃ T₀, is_bounded_matrix T₀ ∧ ∀ i j, ‖T i j - T₀ i j‖ ≤ 1 / b
def analytic_continuation_principle_good_triples_height : Prop := ∀ g M, OpSubgroupStructure 6 g M → ∀ r R, size_bound_condition_good_triples_height g r M R → ∀ (δ e : ℕ) (ι L β : Type) [Fintype ι] (Y : ℝ)
  (S : Finset (triplet_structure (g + r))) (v : triplet_structure (g + r) → ι → ℤ) (f : β → MvPolynomial (coefficient_sum_type g r M) ℂ)
  (Q : L → MvPolynomial (ι ⊕ grid_pair (g + r)) ℂ), 0 < e → 1 ≤ Y → (∀ k, approximation_growth_bounds.complex_structure_matrix Set.univ δ (f k)) →
  (∀ l, (Q l).totalDegree ≤ δ) → (∀ p ∈ S, witt_congruence_pair R p ∧ (∀ k, eval (theta_series_lie_algebra.co M p) (f k) = 0) ∧
    (∀ l, eval (Sum.elim (fun i => (v p i : ℂ)) (eval_grid_pair p)) (Q l) = 0) ∧ ∀ i, |(v p i : ℝ)| ≤ Y) →
  iterated_power_tower_bounded_height_finiteness (Fintype.card ι + 40) (δ + e + Fintype.card ι + E 9 R) * Y ^ (1 / (e : ℝ)) < S.card →
  ∃ p ∈ S, ∃ p' ∈ S, ∃ (T : ℂ → triplet_structure (g + r)) (d : ℂ → ι → ℂ), analytic_matrix_path_property T ∧ smooth_decay_condition d ∧ T 0 = p ∧
    (d 0 = fun i => (v p' i : ℂ)) ∧ is_algebraically_dependent 1 d ∧ (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ p) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, (∀ k, eval (theta_series_lie_algebra.co M (T t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (eval_grid_pair (T t))) (Q l) = 0

def dimensional_cardinality_bound : Prop := universal_property_scheme_good_triples_height 7 fun g r _ _ D R => ∀ (g₁ r₁ e : ℕ) V, g₁ ≤ g → r₁ ≤ r → 0 < e → e ≤ R →
  approximation_growth_bounds.definable_set_via_polynomials (extended_siegel_domain g r) D.θ Set.univ R V → ∀ s ∈ extended_siegel_domain g₁ r₁, ∀ (k N : ℕ) (S : Finset (triplet_structure (g + r))), 1 ≤ N →
    (∀ p ∈ S, p ∈ V ∧ F.dim (extended_siegel_domain g r) D.theta_specialization (D.closure_transfer_across_spans p) = k ∧ ∃ 𝔥, theta_series_lie_algebra.good_sequence_properties 𝔥 (combine_integrals s p) ∧ spectral_gap_data 𝔥 N ∧
      ∀ T ∈ extended_siegel_domain g r, theta_series_lie_algebra.good_sequence_properties 𝔥 (combine_integrals s T) → T ∈ D.closure_transfer_across_spans p) →
    (∀ p ∈ S, ∀ q ∈ S, valid_params_probabilistic_independence_bounds (D.θ p) (D.θ q) → p = q) → E 30 R * (N : ℝ) ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, D.level_relation V p
def bounded_approximation_lie_algebra : Prop := universal_property_scheme_good_triples_height 7 fun g r M 𝔲 D R => ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ), valuation_matrix_data R 𝒢 →
  ∀ (k k₁ : vector_field_and_frame_conditions) [NumberField k] [NumberField k₁] (a : Fin μ → k), ∀ T ∈ approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 fun i => (a i : ℂ),
    ∀ y (t : ℝ), height_bounds_and_theta_series_approximation.epsilon_M M ∈ k → (∀ i, scaling_factor_existence (D.θ T) i ∈ k) → family_of_points M T k₁ y → seminorm_structure M 𝔲 T →
      local_section_membership_in_twisted 𝔲 (approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 fun i => (a i : ℂ)) T → p_adic_condition k (toroidal_decomposition_data M 𝔲 T) t →
      ht y ≤ E 30 R * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + t + Module.finrank ℚ k + ht a)
def main_bessel_function_bound : Prop := ∀ g M, OpSubgroupStructure 8 g M → ∀ r R, size_bound_condition_good_triples_height g r M R → ∃ c ≤ E 130 R, ∀ A : ℝ, 2 ≤ A → ∀ R' : ℕ, R ≤ R' → A ≤ R' →
  ∀ (𝔲 : Sub r) (T T' : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] y y', automorphic_data_structure_automorphic_equivariance_bounds 𝔲 → family_of_points M T k y → family_of_points M T' k y' →
    (p_adic_condition k (inner_derivation_mod (scaling_factor_existence (theta_series_lie_algebra.co M T)) (scaling_factor_existence (theta_series_lie_algebra.co M T'))) (ht y / A + A ^ c) ∨ lie_algebra_approximation_property 𝔲 (A ^ c) T T') ∧
    (p_adic_condition k (fun O => inner_derivation_mod (scaling_factor_existence (theta_series_lie_algebra.co M T)) (scaling_factor_existence (theta_series_lie_algebra.co M T')) O ∧
      (T' ∉ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) T) ∨ toroidal_decomposition_data M 𝔲 T' O)) (ht y / A + A ^ c) ∨ exists_nontrivial_section_with_bound 𝔲 (E 170 R') T')
def bounded_degree_universal_property : Prop := ∀ g M, OpSubgroupStructure 7 g M → ∀ r R, size_bound_condition_good_triples_height g r M R → ∀ (T : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] y, family_of_points M T k y →
  ∃ (𝔥 : Lie (g + r)) (N : ℕ), theta_series_lie_algebra.good_sequence_properties 𝔥 T ∧ (∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ theta_series_lie_algebra.minimal_sub_object T) ∧ spectral_gap_data 𝔥 N ∧
    (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ E 40 R
def pointwise_degree_bound : Prop := universal_property_scheme_good_triples_height 7 fun g r _ _ D R => ∀ p ∈ extended_siegel_domain g r, ∀ d (t : ℝ), is_compatible_galois_descent_and_valuation_bounds (scaling_factor_existence (D.θ p)) d t →
  ∃ N : ℕ, (N : ℝ) ≤ (d + t + 2) ^ E 45 R ∧ D.bound_predicate (D.closure_transfer_across_spans p) N
def main_statement_part2 : Prop := universal_property_scheme_good_triples_height 8 fun g r M 𝔲 D R => ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ), valuation_matrix_data R 𝒢 →
  ∀ a d (H t : ℝ), ∀ p ∈ approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 a, is_compatible_galois_descent_and_valuation_bounds a d H → is_compatible_galois_descent_and_valuation_bounds (Sum.elim a (scaling_factor_existence (D.θ p))) d t →
    ¬ D.level_relation (approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 a) p → is_compatible_galois_descent_and_valuation_bounds (Sum.elim a (scaling_factor_existence (D.θ p))) d ((d + H + 2) ^ E 350 R) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : triplet_structure (g + r)) (𝔫 : Lie (g + r)), (∀ i, σ (a i) = a i) ∧ σ (epsilon_M M) = epsilon_M M ∧
        F.filtered_module_data (extended_siegel_domain g r) D.θ σ p p' ∧ theta_series_lie_algebra.compatible_tau_lie 𝔫 p' ∧ pair_well_formed g 𝔲 ≤ 𝔫 ∧ theta_series_lie_algebra.shifted_set 𝔫 p' ⊆ theta_series_lie_algebra.shifted_set (combined_lie_algebra 𝔲 p') p' ∧
        Module.finrank ℚ 𝔲 < theta_series_lie_algebra.product_height 𝔫 p' ∧ spectral_gap_data 𝔫 (E 350 R)
def main_theorem_implication_chain_good_triples_height : Prop := dimensional_cardinality_bound → bounded_approximation_lie_algebra → main_bessel_function_bound → main_statement_part2
def lie_subalgebra_decomposition_existence : Prop := ∀ g M, OpSubgroupStructure 6 g M → ∀ r R, size_bound_condition_good_triples_height g r M R → ∀ (𝔲 : Sub r) (𝔫 : Lie (g + r)) T, theta_series_lie_algebra.compatible_tau_lie 𝔫 T → pair_well_formed g 𝔲 ≤ 𝔫 → spectral_gap_data 𝔫 R →
  ∃ (𝔮 𝔟 h_lie_subalgebra : Lie (g + r)) (theta_series_sub : Sub r) (D₁ : cell_lifting_data g r M theta_series_sub) (γ : multiplicative_submultiplicative (g + r)), theta_series_lie_algebra.good_sequence_properties 𝔮 T ∧ pair_well_formed g 𝔲 ≤ 𝔟 ∧
    theta_series_lie_algebra.shifted_set 𝔟 T = theta_series_lie_algebra.shifted_set 𝔫 T ∧ lie_algebra_extension_property 𝔮 𝔟 h_lie_subalgebra theta_series_sub ∧ parameter_size_constraints_complexity_degree_bounds D₁ (E 20 R) ∧ fixes_low_vectors γ ∧
    ∀ 𝔩 ∈ ({𝔮, 𝔟, h_lie_subalgebra} : Set (Lie (g + r))), ∃ coset_elem, compatible_data (omega_is_good γ.1) 𝔩 coset_elem ∧ bounded_rational_submodule coset_elem.toSubmodule (E 20 R)

def bounded_counting_condition : Prop := universal_property_scheme_good_triples_height 7 fun g r _ _ D R => ∀ N, {S | D.is_toric_image_set S ∧ D.bound_predicate S N}.ncard ≤ (N + 2) ^ E 30 R ∧
  ∀ S, D.is_toric_image_set S → D.bound_predicate S N → parametric_algebraic_dependence D.θ (F.dim (extended_siegel_domain g r) D.theta_specialization S) ((N + 2) ^ E 30 R) S
def existence_of_polynomial_representation : Prop := ∀ g M, OpSubgroupStructure 8 g M → ∀ r R, size_bound_condition_good_triples_height g r M R → ∀ (𝔥 : Lie (g + r)) T, theta_series_lie_algebra.good_sequence_properties 𝔥 T → spectral_gap_data 𝔥 R →
  ∃ μ ≤ E 180 R, ∃ (ρ : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ coefficient_sum_type g r M) ℤ)), valuation_matrix_data (E 180 R) 𝒢 ∧
    is_compatible_galois_descent_and_valuation_bounds ρ (E 180 R) (E 180 R) ∧ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (theta_series_lie_algebra.shifted_set 𝔥 T) = approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) (theta_series_lie_algebra.co M) 𝒢 ρ
def bilinear_ideal_membership_condition : Prop := ∀ g M, OpSubgroupStructure 9 g M → ∀ r R, size_bound_condition_good_triples_height g r M R → ∀ (𝔮 𝔟 h_lie_subalgebra : Lie (g + r)) theta_series_sub (γ : multiplicative_submultiplicative (g + r)) a,
  lie_algebra_extension_property 𝔮 𝔟 h_lie_subalgebra theta_series_sub → theta_series_lie_algebra.good_sequence_properties 𝔮 a → fixes_low_vectors γ →
  (∀ 𝔩 ∈ ({𝔮, 𝔟, h_lie_subalgebra} : Set (Lie (g + r))), ∃ coset_elem, compatible_data (omega_is_good γ.1) 𝔩 coset_elem ∧ bounded_rational_submodule coset_elem.toSubmodule R) →
  ∃ μ ≤ E 190 R, ∃ (ρ : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ coefficient_sum_type g r M × coefficient_sum_type g r M) ℤ)), valuation_matrix_data (E 190 R) 𝒢 ∧
    is_compatible_galois_descent_and_valuation_bounds ρ (E 190 R) (E 190 R) ∧ ∀ p ∈ extended_siegel_domain g r, ∀ p' ∈ extended_siegel_domain g r,
      (∀ F ∈ 𝒢, aeval (Sum.elim ρ fun k : coefficient_sum_type g r M × coefficient_sum_type g r M => theta_series_lie_algebra.co M p k.1 * theta_series_lie_algebra.co M p' k.2) F = 0) ↔ ∃ δ ∈ star_preserves_lie_bracket g r M, ∃ δ' ∈ star_preserves_lie_bracket g r M,
        theta_series_lie_algebra.good_sequence_properties 𝔮 (multiplicative_action_instance δ.1 p) ∧ theta_series_lie_algebra.good_sequence_properties h_lie_subalgebra (multiplicative_action_instance δ'.1 p') ∧ multiplicative_action_instance δ'.1 p' ∈ theta_series_lie_algebra.shifted_set 𝔟 (multiplicative_action_instance δ.1 p)

section
variable {A κ : Type} [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (is_toric_image_set : Set A → Prop) (sp : A → Set A) (bound_predicate : Set A → ℕ → Prop)
def modular_family_condition (R c : ℕ) : Prop := ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ κ) ℤ), valuation_matrix_data R 𝒢 → ∀ a d (H : ℝ), is_compatible_galois_descent_and_valuation_bounds a d H →
  ∀ p ∈ approximation_structure_probabilistic_independence_bounds X θ 𝒢 a, (∀ i, IsAlgebraic ℚ (scaling_factor_existence (θ p) i)) → ¬ F.level_relation X θ sp (approximation_structure_probabilistic_independence_bounds X θ 𝒢 a) p →
    ∃ N : ℕ, (N : ℝ) ≤ (d + H + 2) ^ c ∧ bound_predicate (sp p) N
def finite_witness_with_height_bound (R c : ℕ) : Prop := ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ κ) ℤ), valuation_matrix_data R 𝒢 → ∀ a d (H : ℝ), is_compatible_galois_descent_and_valuation_bounds a d H →
  ∃ ω : ℕ, (ω : ℝ) ≤ (d + H + 2) ^ c ∧ {W | F.is_maximal_irreducible_in X (F.theta_specialization θ) is_toric_image_set (approximation_structure_probabilistic_independence_bounds X θ 𝒢 a) W}.Finite ∧
    {W | F.is_maximal_irreducible_in X (F.theta_specialization θ) is_toric_image_set (approximation_structure_probabilistic_independence_bounds X θ 𝒢 a) W}.ncard ≤ ω ∧ ∀ W, F.is_maximal_irreducible_in X (F.theta_specialization θ) is_toric_image_set (approximation_structure_probabilistic_independence_bounds X θ 𝒢 a) W →
      parametric_algebraic_dependence θ (F.dim X (F.theta_specialization θ) W) ω W ∧ ∃ S, IsLeast {S | is_toric_image_set S ∧ W ⊆ S} S ∧ bound_predicate S ω
end
def auxiliary_growth_bound_statement : Prop := universal_property_scheme_good_triples_height 9 fun g r _ _ D R => modular_family_condition (extended_siegel_domain g r) D.θ D.closure_transfer_across_spans D.bound_predicate R (E (600 * ((g + r) ^ 2 + 2)) R)
def main_conjunction_of_hypotheses_good_triples_height : Prop := ideal_extension_sum → def_conjecture_hypothesis_coercions_4 → finite_ideal_generator_completeness_good_triples_height → dimensional_cardinality_bound → pointwise_degree_bound → main_statement_part2 → lie_subalgebra_decomposition_existence → bilinear_ideal_membership_condition → auxiliary_growth_bound_statement
def transfer_from_height_to_finiteness : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 is_toric_image_set sp bound_predicate ζ (R c : ℕ), F.presentation_data_descent_data_frobenius_lifting X θ 𝒯 →
  F.Spec X θ is_toric_image_set sp bound_predicate ζ → growth_param_conditions R → Fintype.card κ ≤ R → R ≤ c → bound_predicate X c → (∀ S, is_toric_image_set S → ∃ N, bound_predicate S N) →
  (∀ S N N', N ≤ N' → bound_predicate S N → bound_predicate S N') → (∀ N, {S | is_toric_image_set S ∧ bound_predicate S N}.ncard ≤ (N + 2) ^ c ∧
    ∀ S, is_toric_image_set S → bound_predicate S N → parametric_algebraic_dependence θ (F.dim X (F.theta_specialization θ) S) ((N + 2) ^ c) S) →
  modular_family_condition X θ sp bound_predicate (E 1 R) c → finite_witness_with_height_bound X θ is_toric_image_set bound_predicate R (E 3 c)
def instantiated_finiteness_property : Prop := universal_property_scheme_good_triples_height 9 fun g r _ _ D R => finite_witness_with_height_bound (extended_siegel_domain g r) D.θ D.is_toric_image_set D.bound_predicate R (E (600 * ((g + r) ^ 2 + 3)) R)

end good_triples_height
