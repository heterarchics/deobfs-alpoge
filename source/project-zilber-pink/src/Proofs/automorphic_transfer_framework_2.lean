import Proofs.tangent_space_lie_algebra
import Proofs.analytic_derivations_independence
import Proofs.analytic_chart_group_action
import Proofs.uniform_growth_lower_bound
import Proofs.lie_theoretic_analytic_solution

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework
open Matrix Complex almost_complex_lattice_automorphic Filter Topology Metric MvPolynomial augmented_filter_structure
open matrix_quadratic_form_bounds (triplet_structure valid_params_probabilistic_independence_bounds is_algebraically_dependent fin_g_coproduct)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (finset_inr_univ sym submodule_is_closed_under_commutator)
open matrix_quadratic_form_bounds.F (theta_specialization proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup proper_analytic_action_data analytic_connection_data represented_structure good_set_conditions full_point conjugate_by_gamma_group_action_analytic_solution)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions scaling_factor_existence ht normalized_log_discriminant_height_bounds_and_theta_series_approximation p_adic_condition inner_derivation_mod)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure automorphic_data_structure_automorphic_transfer_framework {g : ℕ} (B : augmented_filter_structure g) (r L M : ℕ) where
  c : group_action_analytic_solution.chart_data_structure B.D
  ε : theta_series_lie_algebra.star_preserves_lie_bracket g r L →* ℤˣ
  a : theta_series_lie_algebra.star_preserves_lie_bracket g r L × B.D.tag_of M → (finset_inr_univ (g + r) ⊕ Fin c.N → ℂ) → finset_inr_univ (g + r) ⊕ Fin c.N → ℂ
  ρ : theta_series_lie_algebra.star_preserves_lie_bracket g r L × B.D.tag_of M →* Matrix (fin_g_coproduct (g + r) ⊕ Fin B.D.n) (fin_g_coproduct (g + r) ⊕ Fin B.D.n) ℤ
  (auxiliary_element_data bounded_degree_condition_witness_weighted_valuation : Matrix (fin_g_coproduct (g + r) ⊕ Fin B.D.n) (fin_g_coproduct (g + r) ⊕ Fin B.D.n) (MvPolynomial (finset_inr_univ (g + r) ⊕ Fin c.N) ℂ))
  op : IsOpen {v : finset_inr_univ (g + r) ⊕ Fin c.N → ℂ | v ∘ .inl ∈ theta_series_lie_algebra.good_uniformization_hypotheses.evaluation_structure_derivation_wronskian_galois_invariance g r ∧ v ∘ .inr ∈ c.Ω}
  law : ∀ v ∈ {v : finset_inr_univ (g + r) ⊕ Fin c.N → ℂ | v ∘ .inl ∈ theta_series_lie_algebra.good_uniformization_hypotheses.evaluation_structure_derivation_wronskian_galois_invariance g r ∧ v ∘ .inr ∈ c.Ω}, a 1 v = v ∧ ∀ γ,
    a γ v ∈ {v : finset_inr_univ (g + r) ⊕ Fin c.N → ℂ | v ∘ .inl ∈ theta_series_lie_algebra.good_uniformization_hypotheses.evaluation_structure_derivation_wronskian_galois_invariance g r ∧ v ∘ .inr ∈ c.Ω} ∧ AnalyticAt ℂ (a γ) v ∧
      ∀ δ, a (δ * γ) v = a δ (a γ v)
  inv : bounded_degree_condition_witness_weighted_valuation * auxiliary_element_data = 1 ∧ fromBlocks (fromBlocks 0 0 0 1 : matrix_quadratic_form_bounds.matrix_over (g + r) ℂ) 0 0 (B.D.filter_add_step B.D.y₀) *
    fromBlocks (fromBlocks 0 0 0 1 : matrix_quadratic_form_bounds.matrix_over (g + r) ℂ) 0 0 (B.D.filter_add_step B.D.y₀) = fromBlocks (fromBlocks 0 0 0 1) 0 0 (B.D.filter_add_step B.D.y₀)
  ha : ∀ γ v, a γ v = Sum.elim (matrix_quadratic_form_bounds.good_uniformization_hypotheses.extend_action γ.1.1 (v ∘ .inl)) (c.cd (multiplicative_action_instance γ.2.1 (c.pt (v ∘ .inr)))) ∧
    ρ γ = fromBlocks ((ε γ.1 : ℤ) • γ.1.1.1) 0 0 γ.2.1.1
  hT : ∀ v, auxiliary_element_data.map (eval v) = fromBlocks (fromBlocks 1 (sym (v ∘ .inl)) 0 1) 0 0 (B.D.e2 (c.B *ᵥ v ∘ .inr)) ∧
    bounded_degree_condition_witness_weighted_valuation.map (eval v) = fromBlocks (fromBlocks 1 (-sym (v ∘ .inl)) 0 1) 0 0 (B.D.e2 (-(c.B *ᵥ v ∘ .inr)))
section
variable {g r L M : ℕ} {B : augmented_filter_structure g} (G : automorphic_data_structure_automorphic_transfer_framework B r L M)
abbrev automorphic_data_structure_automorphic_transfer_framework.to_transfer_data : main_structure_unitary_approximation_setup := ⟨_, _, _, _, G.a, G.ρ, G.auxiliary_element_data, G.bounded_degree_condition_witness_weighted_valuation, _, G.op, G.law, G.inv⟩
def automorphic_data_structure_automorphic_transfer_framework.scaled_y0 (v : finset_inr_univ (g + r) ⊕ Fin G.c.N → ℂ) : B.P r := (sym (v ∘ .inl), G.c.pt (v ∘ .inr))
end
def uniform_statement_scheme_automorphic_transfer_framework (Q : ∀ (g r L M : ℕ) (B : augmented_filter_structure g), automorphic_data_structure_automorphic_transfer_framework B r L M → Prop) : Prop := ∀ g, matrix_quadratic_form_bounds.chain_threshold_structure fun L => ∀ r M B G, 3 ∣ L → 0 < M → 3 ∣ M → Q g r L M B G
def existence_of_character_extension_automorphic_transfer_framework : Prop := ∀ g r L M (B : augmented_filter_structure g) ε, ∃ G : automorphic_data_structure_automorphic_transfer_framework B r L M, G.ε = ε
def analytic_continuation_property_automorphic_transfer_framework_3 : Prop := ∀ g r L M M' (B : augmented_filter_structure g) c₀ (X : theta_series_lie_algebra.good_uniformization_hypotheses.chart_data_structure g r M' L c₀) (κ : Type) [Fintype κ] (θ : vec_2 B.D.n ℝ → κ → ℂ) 𝒯 k₀,
  0 < M → 3 ∣ M → B.D.Base M θ 𝒯 → ∀ x ∈ B.X r, matrix_quadratic_form_bounds.good_uniformization_hypotheses.restrict_upper x.1 ∈ X.U.Ω → θ x.2 k₀ ≠ 0 →
  ∃ (G : automorphic_data_structure_automorphic_transfer_framework B r L M) (U : proper_analytic_action_data G.to_transfer_data (Fin X.n ⊕ Option κ)) (v₁ : _) (C : analytic_connection_data U v₁), G.scaled_y0 v₁ = x ∧ U.Γ = ⊤ ∧ group_action_analytic_solution.good_element_structure_valuation_integral_closure_convergence U ∧
    (∃ P, group_action_analytic_solution.ideal_is_prime_zero_locus U P) ∧ (∀ v ∈ U.Ω, v ∘ .inl ∈ X.U.Ω ∧ U.x v ∘ .inl = X.U.x (v ∘ .inl) ∧ θ (G.scaled_y0 v).2 k₀ ≠ 0 ∧
      ∀ k, U.x v (.inr (some k)) = proportional_entries_from θ k₀ (G.scaled_y0 v).2 k) ∧ (∀ p, ∃ k, C.f (.inr p) = .inr (some k)) ∧
    (∀ p, C.f (.inl p) = .inl (X.C.f p)) ∧ ∀ v ∈ C.W, ∃ Y, C.G v = fromBlocks (X.C.tower_fixed_subgroup (v ∘ .inl)) 0 0 Y
def point_compatibility_property : Prop := uniform_statement_scheme_automorphic_transfer_framework fun _ _ _ _ B G => ∃ R : H.e7_structure B.E G.to_transfer_data, ∀ j v, R.pt j v = B.shifted_value (G.scaled_y0 v)
def representation_and_kernel_property : Prop := uniform_statement_scheme_automorphic_transfer_framework fun g _ _ _ B G => ∃ R : represented_structure G.to_transfer_data ((fin_g_coproduct g ⊕ Fin B.D.n) ⊕ Unit),
  (∀ γ, R.ρ γ = fromBlocks (fromBlocks (theta_series_lie_algebra.submatrix_top_left_sum_type γ.1.1.1) 0 0 γ.2.1.1) 0 0 1) ∧
    ∀ v, R.K v = fromBlocks (fromBlocks (matrix_quadratic_form_bounds.cast_to_complex (theta_series_lie_algebra.delta_i (G.scaled_y0 v).1)) 0 0 ((2 : ℝ) • ad B.D.L ℝ (G.scaled_y0 v).2)) 0 0 0
def connectedness_and_submodule_property : Prop := uniform_statement_scheme_automorphic_transfer_framework fun _ _ _ _ B G => ∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point G.to_transfer_data d e)) Γ
  (𝔥 : Submodule ℂ (group_action_analytic_solution.matrix_over G.to_transfer_data ℂ)), good_set_conditions h S Γ → IsConnected S → submodule_is_closed_under_commutator 𝔥 → (∀ γ ∈ Γ, matrix_quadratic_form_bounds.good_uniformization_hypotheses.inner_derivation_mod 𝔥 (conjugate_by_gamma_group_action_analytic_solution ℂ γ)) →
  (∀ b ∈ 𝔥, b.toBlocks₁₂ = 0 ∧ b.toBlocks₂₁ = 0) → ∃ U : nat_le_mul_class B.E.n, (∀ p ∈ S, B.E.stewart_theorem_identity U (B.shifted_value (G.scaled_y0 p.2.1)) ∧
    ∀ q ∈ S, B.shifted_value (G.scaled_y0 q.2.1) ∈ B.E.shifted_set U (B.shifted_value (G.scaled_y0 p.2.1))) ∧
    ∀ a, transfer_structure_congruence.probability_x B.e 0 a ∈ U → fromBlocks 0 0 0 ((ad B.D.L ℚ a).map (Rat.cast : ℚ → ℂ)) ∈ 𝔥
def main_conjunction_implies_covering : Prop := group_action_analytic_solution.commutator_decomposition_condition → H.connected_set_covering_property → point_compatibility_property → representation_and_kernel_property → connectedness_and_submodule_property
def main_theorem_hypothesis_conjunction : Prop := theta_series_lie_algebra.good_uniformization_hypotheses.finite_cover_existence_good_uniformization_hypotheses → theta_series_lie_algebra.good_uniformization_hypotheses.uniqueness_claim → group_action_analytic_solution.prime_ideal_divisibility_tools → group_action_analytic_solution.nonempty_extension_existence_symmetric_matrix_foundation → group_action_analytic_solution.nonempty_second_extension_existence → group_action_analytic_solution.reduction_and_galois_descent → dimension_and_lattice_properties → analytic_continuation_property_automorphic_transfer_framework_2 → sublattice_dimension_bound → analytic_continuation_property_automorphic_transfer_framework_3 → connectedness_and_submodule_property → property_growth_bound

def analytic_function_existence_property : Prop := base_property_quantifier fun g r M _ _ B κ _ θ => ∃ L, ∃ G : automorphic_data_structure_automorphic_transfer_framework B r L M, ∀ x₁ ∈ B.X r, ∃ (c₀ : theta_series_lie_algebra.coefficient_sum_type g r M × κ) (m : ℕ) (e : theta_series_lie_algebra.coefficient_sum_type g r M × κ → Fin m)
  (Ω : Set (group_action_analytic_solution.upper_triangle_function G.to_transfer_data)) (φ : group_action_analytic_solution.upper_triangle_function G.to_transfer_data → Fin m → ℂ) (H : group_action_analytic_solution.upper_triangle_function G.to_transfer_data → group_action_analytic_solution.matrix_over G.to_transfer_data ℂ) (X : group_action_analytic_solution.finset_inr_univ G.to_transfer_data → group_action_analytic_solution.upper_triangle_function G.to_transfer_data → group_action_analytic_solution.upper_triangle_function G.to_transfer_data)
  (a : group_action_analytic_solution.finset_inr_univ G.to_transfer_data → Fin m → MvPolynomial (Fin m) ℂ) (C : group_action_analytic_solution.finset_inr_univ G.to_transfer_data → group_action_analytic_solution.matrix_over G.to_transfer_data (MvPolynomial (Fin m) ℂ)) (h : B.P r → ℂ),
  h ∈ theta_specialization (slice_by_index (theta_series_lie_algebra.co L) θ) ∧ h x₁ ≠ 0 ∧ Ω = {v ∈ G.to_transfer_data.X | h (G.scaled_y0 v) ≠ 0} ∧ AnalyticOnNhd ℂ φ Ω ∧
  (∀ z, (∀ f, (∀ v ∈ Ω, eval (φ v) f = 0) → eval z f = 0) → z ∈ φ '' Ω) ∧ ∀ v ∈ Ω, slice_by_index (theta_series_lie_algebra.co M) θ (G.scaled_y0 v) c₀ ≠ 0 ∧
    φ v ∘ e = proportional_entries_from (slice_by_index (theta_series_lie_algebra.co M) θ) c₀ (G.scaled_y0 v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧ group_action_analytic_solution.sieve_equidistribution v (H v)⁻¹ ∧
    (H v).toBlocks₁₂ = 0 ∧ (H v).toBlocks₂₁ = 0 ∧ (∀ z, ∃ s : group_action_analytic_solution.finset_inr_univ G.to_transfer_data → ℂ, z = ∑ k, s k • X k v) ∧ ∀ k, AnalyticAt ℂ (X k) v ∧
      (∀ o, fderiv ℂ (fun v => φ v o) v (X k v) = eval (φ v) (a k o)) ∧
      ∀ p q, fderiv ℂ (fun v => H v p q) v (X k v) = ((C k).map (eval (φ v)) * H v) p q
def eventually_good_tower_exists : Prop := base_property_quantifier fun _ r M _ _ B _ _ θ => ∀ V, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) V → ∃ 𝒰 : Set (B.L r), 𝒰.Finite ∧
  ∀ W, matrix_quadratic_form_bounds.F.is_maximal_irreducible_in (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) (exists_bounded_solution_with_divisibility M ⊥) V W → ∃ l ∈ 𝒰, ∃ x, compatible_tau_lie l x ∧
    IsLeast {Z | exists_bounded_solution_with_divisibility M ⊥ Z ∧ W ⊆ Z} (jet_universe_contains_special_set M (shifted_set l x))
def final_hypotheses_implies_dimension_formula : Prop := G.ultrafilter_limit_specialization → local_contractibility → dimension_and_lattice_properties → analytic_parametrization_property_automorphic_transfer_framework → analytic_continuation_property_automorphic_transfer_framework_2 → rank_comparison_and_fiber_condition → property_dimension_bound → countable_cover_property → product_zariski_membership → analytic_continuation_property_automorphic_transfer_framework_3 → property_growth_bound → analytic_function_existence_property → eventually_good_tower_exists
def main_convergence_implication : Prop := local_contractibility → dimension_and_lattice_properties → analytic_continuation_property_automorphic_transfer_framework_2 → rank_comparison_and_fiber_condition → property_dimension_bound → countable_cover_property → eventually_good_tower_exists → property_minimal_cover

def height_bound_for_varieties : Prop := theta_series_lie_algebra.set_indicator_representation fun g r M 𝔲 𝒟 => ∀ (μ : Type) [Fintype μ] (𝒢 : Finset (MvPolynomial (μ ⊕ Fin 𝒟.n) ℤ)),
  (∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) → ∃ C : ℝ,
  ∀ (k k₁ : vector_field_and_frame_conditions) [NumberField k] [NumberField k₁] (a : μ → k) V,
    V = {p ∈ theta_series_lie_algebra.extended_siegel_domain g r | ∀ F ∈ 𝒢, aeval (Sum.elim (fun i => (a i : ℂ)) (𝒟.θ p)) F = 0} → ∀ T ∈ V, ∀ y (t : ℝ),
    theta_series_lie_algebra.height_bounds_and_theta_series_approximation.epsilon_M M ∈ k → (∀ i, scaling_factor_existence (𝒟.θ T) i ∈ k) → theta_series_lie_algebra.height_bounds_and_theta_series_approximation.family_of_points M T k₁ y → theta_series_lie_algebra.height_bounds_and_theta_series_approximation.seminorm_structure M 𝔲 T → theta_series_lie_algebra.height_bounds_and_theta_series_approximation.local_section_membership_in_twisted 𝔲 V T →
    p_adic_condition k (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.toroidal_decomposition_data M 𝔲 T) t → ht y ≤ C * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + t + Module.finrank ℚ k + ht a)
def prop_base_change_condition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) M, 0 < M → 3 ∣ M → ∃ (c : ℝ) (N : ℕ), 0 < N ∧ ∀ y ∈ D.X, ∀ (k : vector_field_and_frame_conditions) [NumberField k]
  (η : Fin (C.r M) × Fin (C.r M) → k), C.ζ 3 ∈ k → C.ζ M ∈ k → (∀ i, (η i : ℂ) = scaling_factor_existence (C.θ M y) i) →
  (∃ ξ, conjugate_root_condition C y k ξ ∧ ht η ≤ c * (ht ξ + 1)) ∧ ∀ y' ∈ D.X, ∀ O : ValuationSubring ℂ, O.valuation (N : ℂ) = 1 →
    inner_derivation_mod (scaling_factor_existence (C.θ M y)) (scaling_factor_existence (C.θ M y')) O → inner_derivation_mod (scaling_factor_existence (C.θ 3 y)) (scaling_factor_existence (C.θ 3 y')) O ∧
      (¬ H.diophantine_triple_conditions C y O → y' ∈ jet_universe_contains_special_set (D.tag_of 3) {y} → y' ∈ jet_universe_contains_special_set (D.tag_of M) {y})
def main_conclusion_automorphic_transfer_framework : Prop := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.trivial_condition_all_g → theta_series_lie_algebra.height_bounds_and_theta_series_approximation.lie_algebra_approximation_bound → height_bound_for_varieties → global_height_bound_automorphic_transfer_framework → prop_base_change_condition → local_contractibility → dimension_and_lattice_properties → finite_set_linear_traversal → property_existence_and_separation → property_dimension_bound → fiberwise_zariski_density_condition → property_cardinality_bound →
  ∀ S, algebraic_point_property S → def_spec_with_algebraic_point S → satisfies_height_bound S → satisfies_height_growth_bound S → sato_tate_condition_automorphic_transfer_framework S → trivial_spectrum S → property_diophantine_bound S
def secondary_conclusion_automorphic_transfer_framework : Prop := Z.induction_scheme_ultraproduct_convergence → Z.existence_of_interpolation_data → Z.subring_containment_property → Z.torus_fourier_theta_series → Z.odd_prime_quadratic_form_condition → global_height_bound_automorphic_transfer_framework → ∀ S, satisfies_height_growth_bound S
def finite_type_cartan_matrix {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (y : vec_2 D.n ℝ) (v : sq_matrix D.n ℤ) : Prop :=
  ∀ σ u, C.is_Galois_equivariant_pair σ y y u → ∀ M, 0 < M → congruent_mod_n M (u M * v) (v * u M)
def lie_bracket_decomposition (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) (v w : sq_matrix D.n ℤ) : Prop := ∃ (V : nat_le_mul_class D.n) (N : ℕ) (p : sq_matrix D.n ℤ) (q : ℚ), D.stewart_theorem_identity V y ∧ D.projection_structure_step_filtration_projection V N p ∧
  w.map (Int.cast : ℤ → ℚ) = q • ∑ i, ∑ j, (p.map (Int.cast : ℤ → ℚ) * (transpose_relation D.L ℚ)⁻¹) i j •
    ⁅ad D.L ℚ (Pi.single i 1), ⁅ad D.L ℚ (Pi.single j 1), v.map (Int.cast : ℤ → ℚ)⁆⁆
def commutation_preservation : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) y v w, finite_type_cartan_matrix C y v → lie_bracket_decomposition D y v w → finite_type_cartan_matrix C y w
def bounded_prime_divisibility : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ U y N v (n : ℕ) (x : Fin n → sq_matrix D.n ℤ) (B : ℝ), D.compatible_tau_lie U y → D.projection_structure_step_filtration_projection U N v → 2 ≤ B →
  (∀ i, matrix_quadratic_form_bounds.number_theoretic_transfer.shift_le_out B (x i)) → group_action_analytic_chart_data.Stab (group_action_analytic_chart_data.diophantine_approx_class y y) (Set.range x) → ∃ V, D.stewart_theorem_identity V y ∧
    (∀ a ∈ D.pp y, a ∈ real_span_lie V ↔ ∀ z : sq_matrix D.n ℝ, (∀ i, Commute (group_action_analytic_chart_data.int_to_real_matrix (x i)) z) → group_action_analytic_chart_data.diophantine_approx_class a a z = 0) ∧
    ((∀ a ∈ real_span_lie V, group_action_analytic_chart_data.diophantine_approx_class a a (group_action_analytic_chart_data.int_to_real_matrix v) = 0) ∨ ∃ (w : sq_matrix D.n ℤ) (m : ℕ), lie_bracket_decomposition D y v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
      ∀ l : ℕ, l.Prime → (∀ i, Commute (H.gamma_existence_2 l (x i)) (H.gamma_existence_2 l w)) → l ∣ m)
end automorphic_transfer_framework
