import Mathlib
import Proofs.analytic_local_solutions
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def e_base_sequence : Prop := ∀ (κ : Type) [Fintype κ] (y : ℂ → κ → ℂ) (A : ℂ → κ → κ → ℂ) (t0 : ℂ),
  (∀ k, AnalyticAt ℂ (fun t => y t k) t0) → (∀ k l, AnalyticAt ℂ (fun t => A t k l) t0) →
    (∀ᶠ t in 𝓝 t0, ∀ k, deriv (fun s => y s k) t = ∑ l, A t k l * y t l) → y t0 = 0 → ∀ᶠ t in 𝓝 t0, y t = 0
def norm_is_seminorm : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)), IsOpen D → matrix_analytic_on ℂ c D → (∀ w ∈ D, (c w).det ≠ 0) →
    (∀ i, matrix_analytic_on ℂ (alternating_bilinear_form_siegel_parabolic_covering c i) D) ∧
    (∀ w ∈ D, ∀ i j, matrix_fderiv ℂ (alternating_bilinear_form_siegel_parabolic_covering c j) w (Pi.single i 1) - matrix_fderiv ℂ (alternating_bilinear_form_siegel_parabolic_covering c i) w (Pi.single j 1) =
      alternating_bilinear_form_siegel_parabolic_covering c i w * alternating_bilinear_form_siegel_parabolic_covering c j w - alternating_bilinear_form_siegel_parabolic_covering c j w * alternating_bilinear_form_siegel_parabolic_covering c i w) ∧
    ∀ (a : ℂ → d → ℂ) (u : ℂ), AnalyticAt ℂ a u → a u ∈ D →
      matrix_fderiv ℂ (fun t => c (a t)) u 1 = (∑ i, deriv (fun t => a t i) u • alternating_bilinear_form_siegel_parabolic_covering c i (a u)) * c (a u)
def main_theorem_hypotheses_a_symmetric_matrix_foundation : Prop := beta_representation_prop → derivation_integrality → norm_is_seminorm
def norm_is_submultiplicative : Prop := ∀ (d n : Type) [Fintype d] [Fintype n] (ω : d → (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ)
  (Δ : Set ℂ) (D : Set (d → ℂ)), good_analytic_map_structure a Δ D → (∀ i, matrix_analytic_on ℂ (ω i) D) → (∀ i p q, algebraic_dependence_identity D fun w => ω i w p q) →
    ∃ double_submodule_via_product ∈ Δ, ∃ (K : Finset d) (μ : d → K → (d → ℂ) → ℂ), (∀ i k, AnalyticAt ℂ (μ i k) (a double_submodule_via_product)) ∧
      ∀ᶠ w in 𝓝 (a double_submodule_via_product), LinearIndependent ℂ (fun k : K => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w
def main_theorem_hypotheses_b_symmetric_matrix_foundation : Prop := beta_representation_prop → triangular_action_conditions → height_bound_implications → norm_is_submultiplicative
def span_membership_from_ode : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] (ω : d → (d → ℂ) → Matrix n n ℂ)
  (a : ℂ → d → ℂ) (double_submodule_via_product : ℂ) (K : Finset d) (μ : d → K → (d → ℂ) → ℂ), AnalyticAt ℂ a double_submodule_via_product →
    (∀ i, matrix_analytic_on ℂ (ω i) {a double_submodule_via_product}) → (∀ i k, AnalyticAt ℂ (μ i k) (a double_submodule_via_product)) →
    (∀ᶠ w in 𝓝 (a double_submodule_via_product), LinearIndependent ℂ (fun k : K => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w) →
    (∀ᶠ u in 𝓝 double_submodule_via_product, ∑ i, deriv (fun t => a t i) u • ω i (a u) = 0 ∧ ∀ j, ∑ i, deriv (fun t => a t i) u •
      (matrix_fderiv ℂ (ω j) (a u) (Pi.single i 1) - matrix_fderiv ℂ (ω i) (a u) (Pi.single j 1)) = 0) →
    ∀ᶠ u in 𝓝 double_submodule_via_product, ∀ j, ω j (a u) ∈ Submodule.span ℂ (Set.range fun i => ω i (a double_submodule_via_product))
def main_theorem_hypotheses_c : Prop := e_base_sequence → span_membership_from_ode
def germ_valuation_axioms : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ) (Δ : Set ℂ) (D : Set (d → ℂ)), good_analytic_map_structure a Δ D → matrix_analytic_on ℂ c D →
    (∀ w ∈ D, (c w).det ≠ 0) → (∀ u ∈ Δ, c (a u) = 1) → (∀ i p q, algebraic_dependence_identity D fun w => alternating_bilinear_form_siegel_parabolic_covering c i w p q) →
    ∃ double_submodule_via_product ∈ Δ, ∑ i, deriv (fun t => a t i) double_submodule_via_product • alternating_bilinear_form_siegel_parabolic_covering c i (a double_submodule_via_product) = 0 ∧
      submodule_is_closed_under_commutator (Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering c i (a double_submodule_via_product))) ∧
      ∀ w ∈ D, ∀ j, alternating_bilinear_form_siegel_parabolic_covering c j w ∈ Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering c i (a double_submodule_via_product))
def matrix_det_nonvanishing_convex_prop : Prop := triangular_action_conditions → height_bound_implications → norm_is_seminorm → norm_is_submultiplicative → span_membership_from_ode → germ_valuation_axioms
def etale_lifting : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)) (𝔥 : Submodule ℂ (Matrix n n ℂ)), IsOpen D → Convex ℝ D →
    matrix_analytic_on ℂ c D → (∀ w ∈ D, (c w).det ≠ 0) → (∀ w ∈ D, ∀ j, alternating_bilinear_form_siegel_parabolic_covering c j w ∈ 𝔥) →
    (∃ w_of_EE_identity ∈ D, c w_of_EE_identity = 1) → ∀ w ∈ D, c w ∈ rational_bounded_by 𝔥
def matrix_lie_algebra_extended_prop : Prop := beta_representation_prop → derivation_integrality → e_base_sequence → norm_is_seminorm → etale_lifting
def analytic_derivative_vanishing : Prop := ∀ (g : ℕ) (d : Type) [Fintype d] (gl_int_to_matrix_R : (d → ℂ) → matrix_over g ℂ) (σ : (d → ℂ) → upper_triangle_function g) (w z : d → ℂ),
  matrix_analytic_on ℂ gl_int_to_matrix_R {w} → AnalyticAt ℂ σ w → (∀ᶠ y in 𝓝 w, (gl_int_to_matrix_R y).toBlocks₁₂ = sym (σ y) * (gl_int_to_matrix_R y).toBlocks₂₂) →
    (gl_int_to_matrix_R w).det ≠ 0 → fderiv ℂ σ w z = 0 → ev (sym (σ w)) (matrix_fderiv ℂ gl_int_to_matrix_R w z * (gl_int_to_matrix_R w)⁻¹) = 0
def hypothesis_for_derivative_vanishing : Prop := beta_representation_prop → analytic_derivative_vanishing
def norm_slice_decomposition : Prop := ∀ (g : ℕ) (d1 d2 : Type) [Fintype d1] [Fintype d2] (τ : triplet_structure g) (ω : d1 ⊕ d2 → matrix_over g ℂ)
  (t : d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → ∑ i, t i • ω i = 0 → (∃ i, t (.inl i) ≠ 0) →
    ∃ E : Submodule ℂ (triplet_structure g), Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E
def analytic_diophantine_approximation : Prop := ∀ (g : ℕ) (m d : Type) [Fintype m] [Fintype d] (U : proper_analytic_action_data g m) (v1 : upper_triangle_function g) (C : analytic_connection_data U v1)
  (h : MvPolynomial d ℂ) (S : Set (full_point g d (topologically_generates g × topologically_generates g))) (Γ : Subgroup (multiplicative_submultiplicative g)) (𝔥 : Submodule ℂ (matrix_over g ℂ))
  (s : (d → ℂ) → upper_triangle_function g) (gl_int_to_matrix_R : (d → ℂ) → matrix_over g ℂ) (w_is_grade_zero : d → ℂ), good_set_conditions h S Γ → IsPreconnected S → Γ ≤ U.Γ →
    (∀ p ∈ S, p.2.1 ∈ U.Ω) → ContinuousAt s w_is_grade_zero → matrix_analytic_on ℂ gl_int_to_matrix_R {w_is_grade_zero} → gl_int_to_matrix_R w_is_grade_zero = C.G (s w_is_grade_zero) →
    (∀ᶠ w in 𝓝 w_is_grade_zero, (w, s w, fun e : topologically_generates g × topologically_generates g => gl_int_to_matrix_R w e.1 e.2) ∈ S ∧ s w ∈ C.W ∧ gl_int_to_matrix_R w * (C.G (s w))⁻¹ ∈ rational_bounded_by 𝔥) →
    ∀ γ ∈ Γ, inner_derivation_mod 𝔥 (conjugate_by_gamma_group_action_analytic_solution ℂ γ)
def hypotheses_for_monodromy : Prop := beta_representation_prop → lattice_fundamental_domain_bound → analytic_diophantine_approximation
def iterated_tower_bounds : Prop := ∀ (g : ℕ) (Γ : Subgroup (multiplicative_submultiplicative g)) (𝔥 : Submodule ℂ (matrix_over g ℂ)) (N : Set (matrix_over g ℚ)), submodule_is_closed_under_commutator 𝔥 →
  (∀ γ ∈ Γ, ∀ b ∈ p_adic_norm_formula 𝔥, conjugate_by_gamma_group_action_analytic_solution ℂ γ b - b ∈ 𝔥) → (∀ a ∈ N, rational_commutator_condition ℂ Γ a) →
    ∀ z ∈ commutator_span (real_span_of_rational_set N : Set (matrix_over g ℝ)), z.map ofReal ∈ 𝔥
def irreducible_triple_structure : Prop := ∀ (g : ℕ) (α : ℂ → upper_triangle_function g) (Δ : Set ℂ) (L : Submodule ℝ (matrix_over g ℝ)), IsPreconnected Δ →
  AnalyticOnNhd ℂ α Δ → Set.MapsTo α Δ (transcendence_flatness_framework g) → ∀ double_submodule_via_product ∈ Δ, sub_equiv_mapped_inductive (upper_to_real_block (α double_submodule_via_product)) L →
    (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → (∀ᶠ u in 𝓝 double_submodule_via_product, upper_to_real_block (α u) - upper_to_real_block (α double_submodule_via_product) ∈ L) →
    ∀ u ∈ Δ, sub_equiv_mapped_inductive (upper_to_real_block (α u)) L ∧ upper_to_real_block (α u) - upper_to_real_block (α double_submodule_via_product) ∈ L ∧
      Module.finrank ℝ ↥(L ⊓ pp (upper_to_real_block (α u))) = Module.finrank ℝ ↥(L ⊓ pp (upper_to_real_block (α double_submodule_via_product)))
def main_composition_theorem_chain : Prop := galois_sum_bound → strip_domain_existence → constant_prime_factor_dim_on_preconnected_set → irreducible_triple_structure
def reduction_and_galois_descent : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1]
  [DecidableEq d2] (U : proper_analytic_action_data g m) (v1 : upper_triangle_function g) (C : analytic_connection_data U v1) (α : ℂ → upper_triangle_function g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ),
    main_hypothesis_bundle_derivation_property_equivalence C α ρ a → ∀ X : refined_local_solution_data C α ρ a, ∃ double_submodule_via_product ∈ X.Δ, ∃ (S : Set (full_point g (d1 ⊕ d2) (topologically_generates g × topologically_generates g)))
      (Γ : Subgroup (multiplicative_submultiplicative g)) (𝔥 : Submodule ℂ (matrix_over g ℂ)) (E : Submodule ℂ (triplet_structure g)),
      Γ ≤ U.Γ ∧ good_set_conditions X.Q.h S Γ ∧ IsConnected S ∧ (∀ p ∈ S, p.2.1 ∈ U.Ω) ∧
      (∀ w ∈ X.D, (w, X.s w, fun e : topologically_generates g × topologically_generates g => X.gl_int_to_matrix_R w e.1 e.2) ∈ S ∧ ∀ j, alternating_bilinear_form_siegel_parabolic_covering X.c j w ∈ 𝔥) ∧
      𝔥 = Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering X.c i (a double_submodule_via_product)) ∧ submodule_is_closed_under_commutator 𝔥 ∧ (∀ γ ∈ Γ, inner_derivation_mod 𝔥 (conjugate_by_gamma_group_action_analytic_solution ℂ γ)) ∧
      Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧ ∀ b ∈ 𝔥, ev (sym (α double_submodule_via_product)) b ∈ E
def main_implication_chain_two_group_action_analytic_solution : Prop := zero_sum_existence → connected_component_subgroup → solution_properties → field_extension_ideal_transfer → germ_valuation_axioms → etale_lifting → analytic_derivative_vanishing → norm_slice_decomposition → analytic_diophantine_approximation → reduction_and_galois_descent
def diophantine_approximation_and_covering : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : proper_analytic_action_data g m) (v1 : upper_triangle_function g)
  (C : analytic_connection_data U v1) (α : ℂ → upper_triangle_function g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), U.Ω ⊆ transcendence_flatness_framework g → main_hypothesis_bundle_derivation_property_equivalence C α ρ a → refined_local_solution_data C α ρ a →
    ∃ double_submodule_via_product ∈ ball (0 : ℂ) ρ, ∃ 𝔫 : LieSubalgebra ℚ (matrix_over g ℚ), (∀ b ∈ 𝔫, anti_commuting_with_J b) ∧
      sub_equiv_mapped_inductive (upper_to_real_block (α double_submodule_via_product)) (real_span_of_rational_set (𝔫 : Set (matrix_over g ℚ))) ∧
      (∀ᶠ u in 𝓝 double_submodule_via_product, upper_to_real_block (α u) - upper_to_real_block (α double_submodule_via_product) ∈ real_span_of_rational_set (𝔫 : Set (matrix_over g ℚ))) ∧
      Module.finrank ℝ ↥(real_span_of_rational_set (𝔫 : Set (matrix_over g ℚ)) ⊓ pp (upper_to_real_block (α double_submodule_via_product))) + 2 ≤ 2 * Fintype.card d1
def main_composite_hypothesis_bundle : Prop := galois_sum_bound → reduction_and_galois_descent → analytic_selection_on_convex_set → lie_subalgebra_existence_and_scalar_extension_symmetric_matrix_foundation_3 → lie_subalgebra_closure_and_nilpotency_transfer_symmetric_matrix_foundation_2 → coeff_map_ideal_image → real_submodule_complex_dim_bound → iterated_tower_bounds → diophantine_approximation_and_covering
def alternative_composite_hypothesis_bundle : Prop := lie_subalgebra_closure_and_nilpotency_transfer_symmetric_matrix_foundation_2 → prime_ideal_divisibility_tools → nonempty_extension_existence_symmetric_matrix_foundation → nonempty_second_extension_existence → irreducible_triple_structure → diophantine_approximation_and_covering → main_rank_bound_statement

theorem main_theorem_symmetric_matrix_foundation_4 (mon : analytic_selection_on_convex_set) (u1 : beta_representation_prop) (double_submodule_via_product : analytic_implies_inverse_det_formula) (delta_x_expansion_sum : galois_sum_bound) (delta_eq_difference : s_unit_equation_bound) (prove_group_action_analyticity : analytic_implies_group_action_cocycle) (h_main_implication : main_implication_chain_lift_frame_transfer_2) (c0 : eigenvalue_bound_set) (symmetric_matrix_foundation_3 : analytic_inverse_function_theorem_symmetric_matrix_foundation_3)
    (local_solution : local_solution_from_hypotheses) (compact_solution_covering_2 : compact_solution_covering) (branch_covering : branch_covering_from_local_solution) (c1 : irreducibility_from_hypotheses_group_action_analytic_solution_2) (connected_component : connected_component_from_hypothesis_group_action_analytic_solution) (main_implies_analytic : main_hypothesis_implies_covering_group_action_analytic_solution) (lie_subalg_existence : lie_subalgebra_existence_and_scalar_extension_symmetric_matrix_foundation_3) (nilpotency_transfer_2 : lie_subalgebra_closure_and_nilpotency_transfer_symmetric_matrix_foundation_2)
    (a3 : coeff_map_ideal_image) (h_const_prime_dim : constant_prime_factor_dim_on_preconnected_set) (dim_bound_implication_2 : dim_bound_implication) (n0 : triangular_action_conditions) (n1 : height_bound_implications) (h_poincare : poincare_implication) (symmetric_matrix_found : dependence_from_independence_axioms_symmetric_matrix_foundation_2) (finite_algebraic_independence_extraction_symmetric_matrix_founda : finite_algebraic_independence_extraction_symmetric_matrix_foundation_2)
    (common_multiple_exists : common_multiple_existence_symmetric_matrix_foundation_3) (square_cubic_bound : derivative_from_independence_axioms) (triple_product_cubic_bound : hypotheses_implies_blowup_group_action_analytic_solution) (blowup_nonempty : hypotheses_implies_blowup_nonempty) (base_hypotheses_2 : base_hypotheses_a) (main_hypotheses_a_2 : main_hypotheses_a) (main_hypotheses_chain_one_2 : main_hypotheses_chain_one) (index_three : e_base_sequence)
    (symmetric_matrix_foundation : main_theorem_hypotheses_a_symmetric_matrix_foundation) (h_symmetric_matrix_2 : main_theorem_hypotheses_b_symmetric_matrix_foundation) (main_theorem_hypotheses : main_theorem_hypotheses_c) (bound_iterated : matrix_det_nonvanishing_convex_prop) (k_leq_R_bound : matrix_lie_algebra_extended_prop) (hypothesis_for_derivative_vanishing_2 : hypothesis_for_derivative_vanishing) (norm_slice_decomp_2 : norm_slice_decomposition)
    (t1 : hypotheses_for_monodromy) (t2 : iterated_tower_bounds) (sum_bounded_by_next_growth : main_composition_theorem_chain) (core : main_implication_chain_two_group_action_analytic_solution) (opaque_implication_3 : main_composite_hypothesis_bundle) (core_derives_rank_bound : alternative_composite_hypothesis_bundle) : main_rank_bound_statement :=
  have h_discriminant_decay := h_main_implication u1 delta_x_expansion_sum delta_eq_difference
  have a' := local_solution c0 symmetric_matrix_foundation_3
  have le_add_dup := h_poincare symmetric_matrix_foundation_3
  have nb := symmetric_matrix_found n0
  have h_self_of_nhds_4 := square_cubic_bound n0 common_multiple_exists
  have mul_e2_eq_self := symmetric_matrix_foundation u1 (double_submodule_via_product u1)
  core_derives_rank_bound nilpotency_transfer_2 (triple_product_cubic_bound n1 le_add_dup nb finite_algebraic_independence_extraction_symmetric_matrix_founda) (blowup_nonempty c0 n1 common_multiple_exists) (base_hypotheses_2 u1 symmetric_matrix_foundation_3) (sum_bounded_by_next_growth delta_x_expansion_sum h_discriminant_decay h_const_prime_dim)
    (opaque_implication_3 delta_x_expansion_sum (core (c1 (prove_group_action_analyticity u1) a' (branch_covering a' compact_solution_covering_2)) (connected_component (prove_group_action_analyticity u1)) (main_hypotheses_a_2 n0 n1 le_add_dup nb h_self_of_nhds_4)
      (main_hypotheses_chain_one_2 u1 (double_submodule_via_product u1) n0 le_add_dup nb h_self_of_nhds_4) (bound_iterated n0 n1 mul_e2_eq_self (h_symmetric_matrix_2 u1 n0 n1) (main_theorem_hypotheses index_three)) (k_leq_R_bound u1 (double_submodule_via_product u1) index_three mul_e2_eq_self) (hypothesis_for_derivative_vanishing_2 u1) norm_slice_decomp_2
      (t1 u1 (main_implies_analytic (prove_group_action_analyticity u1)))) mon lie_subalg_existence nilpotency_transfer_2 a3 (dim_bound_implication_2 delta_x_expansion_sum) t2)
end matrix_quadratic_form_bounds.good_uniformization_hypotheses
