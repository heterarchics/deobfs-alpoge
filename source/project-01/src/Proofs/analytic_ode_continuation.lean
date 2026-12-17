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
    (∀ i, matrix_analytic_on ℂ (sigma_ratio c i) D) ∧
    (∀ w ∈ D, ∀ i j, matrix_fderiv ℂ (sigma_ratio c j) w (Pi.single i 1) - matrix_fderiv ℂ (sigma_ratio c i) w (Pi.single j 1) =
      sigma_ratio c i w * sigma_ratio c j w - sigma_ratio c j w * sigma_ratio c i w) ∧
    ∀ (a : ℂ → d → ℂ) (u : ℂ), AnalyticAt ℂ a u → a u ∈ D →
      matrix_fderiv ℂ (fun t => c (a t)) u 1 = (∑ i, deriv (fun t => a t i) u • sigma_ratio c i (a u)) * c (a u)
def main_theorem_hypotheses_a_symmetric_matrix_foundation : Prop := subfield_containment_prop → derivation_integrality → norm_is_seminorm
def norm_is_submultiplicative : Prop := ∀ (d n : Type) [Fintype d] [Fintype n] (ω : d → (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ)
  (Δ : Set ℂ) (D : Set (d → ℂ)), good_analytic_map_structure a Δ D → (∀ i, matrix_analytic_on ℂ (ω i) D) → (∀ i p q, algebraic_dependence_identity D fun w => ω i w p q) →
    ∃ primrec_snd_unpair ∈ Δ, ∃ (K : Finset d) (μ : d → K → (d → ℂ) → ℂ), (∀ i k, AnalyticAt ℂ (μ i k) (a primrec_snd_unpair)) ∧
      ∀ᶠ w in 𝓝 (a primrec_snd_unpair), LinearIndependent ℂ (fun k : K => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w
def main_theorem_hypotheses_b_symmetric_matrix_foundation : Prop := subfield_containment_prop → theta_nonvanishing_bound → height_bound_implications → norm_is_submultiplicative
def span_membership_from_ode : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] (ω : d → (d → ℂ) → Matrix n n ℂ)
  (a : ℂ → d → ℂ) (primrec_snd_unpair : ℂ) (K : Finset d) (μ : d → K → (d → ℂ) → ℂ), AnalyticAt ℂ a primrec_snd_unpair →
    (∀ i, matrix_analytic_on ℂ (ω i) {a primrec_snd_unpair}) → (∀ i k, AnalyticAt ℂ (μ i k) (a primrec_snd_unpair)) →
    (∀ᶠ w in 𝓝 (a primrec_snd_unpair), LinearIndependent ℂ (fun k : K => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w) →
    (∀ᶠ u in 𝓝 primrec_snd_unpair, ∑ i, deriv (fun t => a t i) u • ω i (a u) = 0 ∧ ∀ j, ∑ i, deriv (fun t => a t i) u •
      (matrix_fderiv ℂ (ω j) (a u) (Pi.single i 1) - matrix_fderiv ℂ (ω i) (a u) (Pi.single j 1)) = 0) →
    ∀ᶠ u in 𝓝 primrec_snd_unpair, ∀ j, ω j (a u) ∈ Submodule.span ℂ (Set.range fun i => ω i (a primrec_snd_unpair))
def main_theorem_hypotheses_c : Prop := e_base_sequence → span_membership_from_ode
def symmetry_condition : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ) (Δ : Set ℂ) (D : Set (d → ℂ)), good_analytic_map_structure a Δ D → matrix_analytic_on ℂ c D →
    (∀ w ∈ D, (c w).det ≠ 0) → (∀ u ∈ Δ, c (a u) = 1) → (∀ i p q, algebraic_dependence_identity D fun w => sigma_ratio c i w p q) →
    ∃ primrec_snd_unpair ∈ Δ, ∑ i, deriv (fun t => a t i) primrec_snd_unpair • sigma_ratio c i (a primrec_snd_unpair) = 0 ∧
      submodule_is_closed_under_commutator (Submodule.span ℂ (Set.range fun i => sigma_ratio c i (a primrec_snd_unpair))) ∧
      ∀ w ∈ D, ∀ j, sigma_ratio c j w ∈ Submodule.span ℂ (Set.range fun i => sigma_ratio c i (a primrec_snd_unpair))
def matrix_det_nonvanishing_convex_prop : Prop := theta_nonvanishing_bound → height_bound_implications → norm_is_seminorm → norm_is_submultiplicative → span_membership_from_ode → symmetry_condition
def etale_lifting : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)) (𝔥 : Submodule ℂ (Matrix n n ℂ)), IsOpen D → Convex ℝ D →
    matrix_analytic_on ℂ c D → (∀ w ∈ D, (c w).det ≠ 0) → (∀ w ∈ D, ∀ j, sigma_ratio c j w ∈ 𝔥) →
    (∃ period_matrix_col0 ∈ D, c period_matrix_col0 = 1) → ∀ w ∈ D, c w ∈ height_axiom_structure 𝔥
def matrix_lie_algebra_extended_prop : Prop := subfield_containment_prop → derivation_integrality → e_base_sequence → norm_is_seminorm → etale_lifting
def analytic_derivative_vanishing : Prop := ∀ (g : ℕ) (d : Type) [Fintype d] (block_map : (d → ℂ) → real_matrix g ℂ) (σ : (d → ℂ) → upper_triangle_function g) (w z : d → ℂ),
  matrix_analytic_on ℂ block_map {w} → AnalyticAt ℂ σ w → (∀ᶠ y in 𝓝 w, (block_map y).toBlocks₁₂ = sym (σ y) * (block_map y).toBlocks₂₂) →
    (block_map w).det ≠ 0 → fderiv ℂ σ w z = 0 → ev (sym (σ w)) (matrix_fderiv ℂ block_map w z * (block_map w)⁻¹) = 0
def hypothesis_for_derivative_vanishing : Prop := subfield_containment_prop → analytic_derivative_vanishing
def norm_slice_decomposition : Prop := ∀ (g : ℕ) (d1 d2 : Type) [Fintype d1] [Fintype d2] (τ : valuation_ring_structure g) (ω : d1 ⊕ d2 → real_matrix g ℂ)
  (t : d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → ∑ i, t i • ω i = 0 → (∃ i, t (.inl i) ≠ 0) →
    ∃ E : Submodule ℂ (valuation_ring_structure g), Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E
def analytic_diophantine_approximation : Prop := ∀ (g : ℕ) (m d : Type) [Fintype m] [Fintype d] (U : proper_analytic_action_data g m) (v1 : upper_triangle_function g) (C : analytic_connection_data U v1)
  (h : MvPolynomial d ℂ) (S : Set (product_formula_admissible g d (dimension_type g × dimension_type g))) (Γ : Subgroup (multiplicative_submultiplicative g)) (𝔥 : Submodule ℂ (real_matrix g ℂ))
  (s : (d → ℂ) → upper_triangle_function g) (block_map : (d → ℂ) → real_matrix g ℂ) (kronecker_delta_index : d → ℂ), good_set_conditions h S Γ → IsPreconnected S → Γ ≤ U.Γ →
    (∀ p ∈ S, p.2.1 ∈ U.Ω) → ContinuousAt s kronecker_delta_index → matrix_analytic_on ℂ block_map {kronecker_delta_index} → block_map kronecker_delta_index = C.G (s kronecker_delta_index) →
    (∀ᶠ w in 𝓝 kronecker_delta_index, (w, s w, fun e : dimension_type g × dimension_type g => block_map w e.1 e.2) ∈ S ∧ s w ∈ C.W ∧ block_map w * (C.G (s w))⁻¹ ∈ height_axiom_structure 𝔥) →
    ∀ γ ∈ Γ, inner_derivation_mod 𝔥 (conjugate_by_gamma_group_action_analytic_solution ℂ γ)
def hypotheses_for_monodromy : Prop := subfield_containment_prop → lattice_fundamental_domain_bound → analytic_diophantine_approximation
def iterated_tower_bounds : Prop := ∀ (g : ℕ) (Γ : Subgroup (multiplicative_submultiplicative g)) (𝔥 : Submodule ℂ (real_matrix g ℂ)) (N : Set (real_matrix g ℚ)), submodule_is_closed_under_commutator 𝔥 →
  (∀ γ ∈ Γ, ∀ b ∈ hermitian_norm 𝔥, conjugate_by_gamma_group_action_analytic_solution ℂ γ b - b ∈ 𝔥) → (∀ a ∈ N, rational_commutator_condition ℂ Γ a) →
    ∀ z ∈ commutator_span (real_span_of_rational_set N : Set (real_matrix g ℝ)), z.map ofReal ∈ 𝔥
def approximation_hypotheses_valuation_definitions : Prop := ∀ (g : ℕ) (α : ℂ → upper_triangle_function g) (Δ : Set ℂ) (L : Submodule ℝ (real_matrix g ℝ)), IsPreconnected Δ →
  AnalyticOnNhd ℂ α Δ → Set.MapsTo α Δ (transcendence_flatness_framework g) → ∀ primrec_snd_unpair ∈ Δ, sub_equiv_mapped_inductive (upper_to_real_block (α primrec_snd_unpair)) L →
    (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → (∀ᶠ u in 𝓝 primrec_snd_unpair, upper_to_real_block (α u) - upper_to_real_block (α primrec_snd_unpair) ∈ L) →
    ∀ u ∈ Δ, sub_equiv_mapped_inductive (upper_to_real_block (α u)) L ∧ upper_to_real_block (α u) - upper_to_real_block (α primrec_snd_unpair) ∈ L ∧
      Module.finrank ℝ ↥(L ⊓ pp (upper_to_real_block (α u))) = Module.finrank ℝ ↥(L ⊓ pp (upper_to_real_block (α primrec_snd_unpair)))
def main_composition_theorem_chain : Prop := galois_sum_bound → strip_domain_existence → constant_prime_factor_dim_on_preconnected_set → approximation_hypotheses_valuation_definitions
def parametric_bounded_length : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1]
  [DecidableEq d2] (U : proper_analytic_action_data g m) (v1 : upper_triangle_function g) (C : analytic_connection_data U v1) (α : ℂ → upper_triangle_function g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ),
    exterior_clifford_module_structure C α ρ a → ∀ X : refined_local_solution_data C α ρ a, ∃ primrec_snd_unpair ∈ X.Δ, ∃ (S : Set (product_formula_admissible g (d1 ⊕ d2) (dimension_type g × dimension_type g)))
      (Γ : Subgroup (multiplicative_submultiplicative g)) (𝔥 : Submodule ℂ (real_matrix g ℂ)) (E : Submodule ℂ (valuation_ring_structure g)),
      Γ ≤ U.Γ ∧ good_set_conditions X.Q.h S Γ ∧ IsConnected S ∧ (∀ p ∈ S, p.2.1 ∈ U.Ω) ∧
      (∀ w ∈ X.D, (w, X.s w, fun e : dimension_type g × dimension_type g => X.block_map w e.1 e.2) ∈ S ∧ ∀ j, sigma_ratio X.c j w ∈ 𝔥) ∧
      𝔥 = Submodule.span ℂ (Set.range fun i => sigma_ratio X.c i (a primrec_snd_unpair)) ∧ submodule_is_closed_under_commutator 𝔥 ∧ (∀ γ ∈ Γ, inner_derivation_mod 𝔥 (conjugate_by_gamma_group_action_analytic_solution ℂ γ)) ∧
      Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧ ∀ b ∈ 𝔥, ev (sym (α primrec_snd_unpair)) b ∈ E
def main_implication_chain_two_group_action_analytic_solution : Prop := zero_sum_existence → connected_component_subgroup → solution_properties → field_extension_ideal_transfer → symmetry_condition → etale_lifting → analytic_derivative_vanishing → norm_slice_decomposition → analytic_diophantine_approximation → parametric_bounded_length
def diophantine_approximation_and_covering : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : proper_analytic_action_data g m) (v1 : upper_triangle_function g)
  (C : analytic_connection_data U v1) (α : ℂ → upper_triangle_function g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), U.Ω ⊆ transcendence_flatness_framework g → exterior_clifford_module_structure C α ρ a → refined_local_solution_data C α ρ a →
    ∃ primrec_snd_unpair ∈ ball (0 : ℂ) ρ, ∃ 𝔫 : LieSubalgebra ℚ (real_matrix g ℚ), (∀ b ∈ 𝔫, anti_commuting_with_J b) ∧
      sub_equiv_mapped_inductive (upper_to_real_block (α primrec_snd_unpair)) (real_span_of_rational_set (𝔫 : Set (real_matrix g ℚ))) ∧
      (∀ᶠ u in 𝓝 primrec_snd_unpair, upper_to_real_block (α u) - upper_to_real_block (α primrec_snd_unpair) ∈ real_span_of_rational_set (𝔫 : Set (real_matrix g ℚ))) ∧
      Module.finrank ℝ ↥(real_span_of_rational_set (𝔫 : Set (real_matrix g ℚ)) ⊓ pp (upper_to_real_block (α primrec_snd_unpair))) + 2 ≤ 2 * Fintype.card d1
def main_composite_hypothesis_bundle : Prop := galois_sum_bound → parametric_bounded_length → height_bound_period → lie_subalgebra_existence_and_scalar_extension_symmetric_matrix_foundation_3 → lie_subalgebra_closure_and_nilpotency_transfer_symmetric_matrix_foundation_2 → coeff_map_ideal_image → real_submodule_complex_dim_bound → iterated_tower_bounds → diophantine_approximation_and_covering
def alternative_composite_hypothesis_bundle : Prop := lie_subalgebra_closure_and_nilpotency_transfer_symmetric_matrix_foundation_2 → prime_ideal_divisibility_tools → nonempty_extension_existence_symmetric_matrix_foundation → nonempty_second_extension_existence → approximation_hypotheses_valuation_definitions → diophantine_approximation_and_covering → main_rank_bound_statement

theorem main_theorem_symmetric_matrix_foundation_4 (mon : height_bound_period) (u1 : subfield_containment_prop) (primrec_snd_unpair : analytic_implies_inverse_det_formula) (aeval_ring_hom_transcendence_composite_result : galois_sum_bound) (j_cusp_form_discriminant_decay : s_unit_equation_bound) (prove_group_action_analyticity : analytic_implies_group_action_cocycle) (h_main_implication : main_implication_chain_lift_frame_transfer_2) (c0 : valuation_etale_compatibility) (symmetric_matrix_foundation_3 : analytic_inverse_function_theorem_symmetric_matrix_foundation_3)
    (local_solution : local_solution_from_hypotheses) (compact_solution_covering_2 : compact_solution_covering) (branch_covering : branch_covering_from_local_solution) (c1 : irreducibility_from_hypotheses_group_action_analytic_solution_2) (connected_component : connected_component_from_hypothesis_group_action_analytic_solution) (main_implies_analytic : main_hypothesis_implies_covering_group_action_analytic_solution) (lie_subalg_existence : lie_subalgebra_existence_and_scalar_extension_symmetric_matrix_foundation_3) (nilpotency_transfer : lie_subalgebra_closure_and_nilpotency_transfer_symmetric_matrix_foundation_2)
    (a3 : coeff_map_ideal_image) (h_const_prime_dim : constant_prime_factor_dim_on_preconnected_set) (dim_bound_implication_2 : dim_bound_implication) (n0 : theta_nonvanishing_bound) (n1 : height_bound_implications) (h_poincare : poincare_implication) (symmetric_matrix_found : dependence_from_independence_axioms_symmetric_matrix_foundation_2) (finite_algebraic_independence_extraction_symmetric_matrix_founda : finite_algebraic_independence_extraction_symmetric_matrix_foundation_2)
    (common_multiple_exists : common_multiple_existence_symmetric_matrix_foundation_3) (square_cubic_bound : derivative_from_independence_axioms) (triple_product_cubic_bound : hypotheses_implies_blowup_group_action_analytic_solution) (blowup_nonempty : hypotheses_implies_blowup_nonempty) (base_hypotheses_2 : base_hypotheses_a) (main_hypotheses_a_2 : main_hypotheses_a) (main_hypotheses_chain_one_2 : main_hypotheses_chain_one) (index_three : e_base_sequence)
    (symmetric_matrix_foundation : main_theorem_hypotheses_a_symmetric_matrix_foundation) (h_symmetric_matrix : main_theorem_hypotheses_b_symmetric_matrix_foundation) (main_theorem_hypotheses : main_theorem_hypotheses_c) (box_power : matrix_det_nonvanishing_convex_prop) (box_scalar_multiple : matrix_lie_algebra_extended_prop) (hypothesis_for_derivative_vanishing_2 : hypothesis_for_derivative_vanishing) (norm_slice_decomp_2 : norm_slice_decomposition)
    (t1 : hypotheses_for_monodromy) (t2 : iterated_tower_bounds) (bound_on_bind_one_pow_height_bound_parameters : main_composition_theorem_chain) (core : main_implication_chain_two_group_action_analytic_solution) (symplectic_action_implies_matrix_en : main_composite_hypothesis_bundle) (core_derives_rank_bound : alternative_composite_hypothesis_bundle) : main_rank_bound_statement :=
  have h_discriminant_decay := h_main_implication u1 aeval_ring_hom_transcendence_composite_result j_cusp_form_discriminant_decay
  have a' := local_solution c0 symmetric_matrix_foundation_3
  have nonarchimedean_valuation_sum_bound := h_poincare symmetric_matrix_foundation_3
  have nb := symmetric_matrix_found n0
  have h_self_of_nhds_4 := square_cubic_bound n0 common_multiple_exists
  have b_prime_anticommutes_with_a := symmetric_matrix_foundation u1 (primrec_snd_unpair u1)
  core_derives_rank_bound nilpotency_transfer (triple_product_cubic_bound n1 nonarchimedean_valuation_sum_bound nb finite_algebraic_independence_extraction_symmetric_matrix_founda) (blowup_nonempty c0 n1 common_multiple_exists) (base_hypotheses_2 u1 symmetric_matrix_foundation_3) (bound_on_bind_one_pow_height_bound_parameters aeval_ring_hom_transcendence_composite_result h_discriminant_decay h_const_prime_dim)
    (symplectic_action_implies_matrix_en aeval_ring_hom_transcendence_composite_result (core (c1 (prove_group_action_analyticity u1) a' (branch_covering a' compact_solution_covering_2)) (connected_component (prove_group_action_analyticity u1)) (main_hypotheses_a_2 n0 n1 nonarchimedean_valuation_sum_bound nb h_self_of_nhds_4)
      (main_hypotheses_chain_one_2 u1 (primrec_snd_unpair u1) n0 nonarchimedean_valuation_sum_bound nb h_self_of_nhds_4) (box_power n0 n1 b_prime_anticommutes_with_a (h_symmetric_matrix u1 n0 n1) (main_theorem_hypotheses index_three)) (box_scalar_multiple u1 (primrec_snd_unpair u1) index_three b_prime_anticommutes_with_a) (hypothesis_for_derivative_vanishing_2 u1) norm_slice_decomp_2
      (t1 u1 (main_implies_analytic (prove_group_action_analyticity u1)))) mon lie_subalg_existence nilpotency_transfer a3 (dim_bound_implication_2 aeval_ring_hom_transcendence_composite_result) t2)
end matrix_quadratic_form_bounds.good_uniformization_hypotheses
