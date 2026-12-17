module
public import Proofs.polynomial_weighted_map
public import Proofs.step_function_transforms
import Proofs.indicator_matrix_lattice

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

def scaled_ker_projection (D : matrix_step_function_data_structure M k) (v : Fin k) (a : ℤ) : Submodule K M.W := submodule_of_sub ((D.z v).step a)

private theorem shear_matrix_eq (a : K) : one_point_matrix_matrix_step_filtration_foundations (a : OnePoint K) = !![1, -a; 0, 1] := rfl

variable {D : matrix_step_function_data_structure M k} {b : Fin k → K}
theorem filtration_antitone_filtration_weighted_representation (v : Fin k) : Antitone (scaled_ker_projection D v) := fun _ _ h => sub_le_implies_sub_le ((D.z v).anti (Int.cast_le.2 h))
theorem below_threshold_is_bot (v : Fin k) (a : ℤ) (ha : (D.R v : ℤ) < a) : scaled_ker_projection D v a = ⊥ := by
  have hle := matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 ((D.z v).anti (by exact_mod_cast ha : (D.R v : ℝ) + 1 ≤ a))
  rw [(D.int v).2.2] at hle
  refine eq_bot_iff.2 fun x hx => ?_
  simpa [Submodule.mem_bot, funext_iff] using hle (mem_constant_submodule_iff.1 hx)

variable (hg : ∀ v, D.g v = one_point_matrix_matrix_step_filtration_foundations (b v : OnePoint K))
include hg
theorem one_point_injective_from_span : Function.Injective b := by
  intro v w h
  by_contra hvw
  simpa [hg, shear_matrix_eq, h] using D.reduced_matrix_construction hvw
theorem d_R_equals_composition_b_scaled : D.product_degree_multiplicative = prod_linear_factors_filtration_weighted_representation b fun v => 2 * D.R v := by
  refine Finset.prod_congr rfl fun v _ => ?_
  simp [hg v, shear_matrix_eq, matrix_row_to_poly, sub_eq_add_neg]
theorem mem_D_basis_iff_existence {e : ℕ} {x : Fin e → M.W} : x ∈ (D.atom_collection e).1 ↔ ∀ v, ∃ u : Fin e → M.W,
    (∀ j : Fin e, u j ∈ scaled_ker_projection D v (D.R v - (j : ℕ))) ∧ multiplicative_action_instance M.W (left_J_negation (one_point_matrix_matrix_step_filtration_foundations (b v : OnePoint K)) e) u = x := by
  rw [matrix_step_function_data_structure.atom_collection, ← Finset.inf_univ_eq_iInf, matroid_structure_entropy_decomposition_determinant_4.Sub.finset_inf_carrier, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]
  refine forall_congr' fun v => ?_
  rw [← hg v, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists]
  refine exists_congr fun u => and_congr_left' ?_
  simp only [pi_mem_iff_forall, scaled_ker_projection, mem_constant_submodule_iff]
  push_cast
  rfl

theorem scaled_x_satisfies {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.atom_collection e).1) {c : ℤ} (hc : c + e ≤ D.is_real_vector + 1) :
    poly_degree_bound_structure b (scaled_ker_projection D) c ((to_mvpolynomial (prod_linear_factors_filtration_weighted_representation b D.R))⁻¹ • pair_shift K e x) := by
  refine ⟨fun v => ?_, fun s hs => scalar_mul_module_closure (inverse_denom_in_local_ring (prod_pow_x_minus_c_nonzero_eval D.R hs))
    (by rw [algebra_map]; exact sum_mem fun i _ => tensor_valuation_membership (poly_in_local_ring s _) trivial), ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (mem_D_basis_iff_existence hg).1 hx v
    obtain ⟨q, zero_character_bounded_denominator, h_pow_bound_3⟩ := prod_pow_x_minus_c_factorization D.R (one_point_injective_from_span hg) v
    rw [binomial_expansion_filtration_weighted_representation, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    have e1 : (to_mvpolynomial (prod_linear_factors_filtration_weighted_representation b D.R))⁻¹ * to_mvpolynomial ((X - C (b v)) ^ (j : ℕ)) =
        teichm_ller_lift (b v) ^ (-((D.R v : ℤ) - (j : ℕ))) * (to_mvpolynomial q)⁻¹ := by
      rw [h_pow_bound_3, map_mul, map_pow, map_pow, algebraic_map_linear_poly, neg_sub, zpow_sub₀ (ne_zero_filtration_weighted_representation _), zpow_natCast, zpow_natCast]
      field_simp
    rw [smul_tmul', smul_eq_mul, e1, ← smul_eq_mul, ← smul_tmul']
    exact generator_in_filtration _ (inverse_denom_in_local_ring zero_character_bounded_denominator) (hu j)
  · rw [smul_smul, algebra_map, Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [smul_tmul', smul_eq_mul, mul_assoc, inv_mul_eq_div]
    refine tensor_valuation_membership (X_pow_times_frac_infty_sufficient c (prod_linear_factors_ne_zero b D.R) ?_) trivial
    rw [natDegree_X_pow, prod_pow_x_minus_c_nat_degree]
    simp only [matrix_step_function_data_structure.is_real_vector] at hc
    omega

theorem scaled_x_in_gen {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.atom_collection e).1) {c : ℤ} (hc : c + e ≤ D.is_real_vector + 1) :
    pair_shift K e x ∈ gen b (scaled_ker_projection D) c := by
  exact (Submodule.smul_mem_iff _ (inv_ne_zero (eval_ne_zero_of_ne_zero (prod_linear_factors_ne_zero _ _)))).1
    (Submodule.subset_span (s := {w | poly_degree_bound_structure b (scaled_ker_projection D) c w}) (scaled_x_satisfies hg hx hc))

theorem extended_x_in_gen {e e' : ℕ} (he : e ≤ e') {x : Fin e' → M.W} (hx : x ∈ (D.shifted_supremum_submodule e e').1) {c : ℤ}
    (hc : c + e ≤ D.is_real_vector + 1) : pair_shift K e' x ∈ gen b (scaled_ker_projection D) c := by
  rw [matrix_step_function_data_structure.shifted_supremum_submodule, finite_strict_complete_distance.carrier_sup_eq_iSup_carrier] at hx
  refine Submodule.iSup_induction _ (motive := fun x => pair_shift K e' x ∈ gen b (scaled_ker_projection D) c) hx (fun i y hy => ?_)
    (by simp) (fun _ _ hy hy' => by simpa using add_mem hy hy')
  obtain ⟨x0, hx0, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
  rw [polynomial_shift (by rw [natDegree_X_pow]; omega)]
  exact Submodule.smul_mem _ _ (scaled_x_in_gen hg hx0 hc)

theorem y_in_gen_same_index {e : ℕ} {y : Fin e → M.W} (hy : y ∈ (D.full_convolution_bound e e).1) {c : ℤ} (hc : c + e ≤ D.is_real_vector + 1) :
    pair_shift K e y ∈ gen b (scaled_ker_projection D) c := by
  have h := extended_x_in_gen hg ((min_le_left _ _).trans (Nat.le_add_right e (2 * D.is_real_vector))) hy
    (c := c) (by push_cast; omega)
  rw [polynomial_shift (le_of_eq (by rw [d_R_equals_composition_b_scaled hg, prod_pow_x_minus_c_nat_degree, matrix_step_function_data_structure.is_real_vector, Finset.mul_sum]))] at h
  exact (Submodule.smul_mem_iff _ (eval_ne_zero_of_ne_zero (d_R_equals_composition_b_scaled hg ▸ prod_linear_factors_ne_zero _ _))).1 h

theorem coefficients_in_D_modules {e : ℕ} (v : Fin k) {u : Fin e → M.W} {w} (hw : w ∈ transfer_structure_linear_algebra_transfer (b v) (scaled_ker_projection D v))
    (h : ∑ j : Fin e, to_mvpolynomial ((X - C (b v)) ^ (j : ℕ)) ⊗ₜ[K] u j = to_mvpolynomial (prod_linear_factors_filtration_weighted_representation b D.R) • w) (j : Fin e) :
    u j ∈ scaled_ker_projection D v (D.R v - (j : ℕ)) := by
  by_contra hj
  obtain ⟨φ, h_phi_eval_eq, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hj inferInstance
  have phi_bound : ∀ y ∈ scaled_ker_projection D v (D.R v - (j : ℕ)), φ y = 0 := fun y hy => by
    simpa [hφ] using Submodule.mem_map_of_mem (f := φ) hy
  have hO := dual_filtration_vanishing (filtration_antitone_filtration_weighted_representation v) phi_bound hw
  obtain ⟨q, -, h_pow_bound_3⟩ := prod_pow_x_minus_c_factorization D.R (one_point_injective_from_span hg) v
  have co_intertwining := congrArg (co φ) h
  rw [co_linear_combination, LinearMap.map_smul, h_pow_bound_3, map_mul, map_pow, algebraic_map_linear_poly, smul_eq_mul] at co_intertwining
  have hR : teichm_ller_lift (b v) ^ D.R v = teichm_ller_lift (b v) ^ ((j : ℕ) + 1) * teichm_ller_lift (b v) ^ (((D.R v : ℤ) - (j : ℕ)) - 1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (ne_zero_filtration_weighted_representation _)]; congr 1; push_cast; ring
  refine h_phi_eval_eq (coeff_vanishes_higher_order_divisibility (fun i => φ (u i)) j (valuation_ring_factor_of_root (mul_mem (poly_in_local_ring _ q) hO) ?_))
  rw [co_intertwining, hR]; ring

variable [IsAlgClosed K]
theorem existence_from {c : ℤ} {w} (hw : poly_degree_bound_structure b (scaled_ker_projection D) c w) {e : ℕ} (he : (D.is_real_vector : ℤ) < c + e) :
    ∃ x ∈ (D.atom_collection e).1, pair_shift K e x = to_mvpolynomial (prod_linear_factors_filtration_weighted_representation b D.R) • w := by
  have hP := eval_ne_zero_of_ne_zero (prod_linear_factors_ne_zero b D.R)
  have hreg : ∀ s : K, to_mvpolynomial (prod_linear_factors_filtration_weighted_representation b D.R) • w ∈ regular_span_submodule (s : OnePoint K) (⊤ : Submodule K M.W) := fun s => by
    by_cases hs : ∃ v, s = b v
    · obtain ⟨v, rfl⟩ := hs
      obtain ⟨q, -, h_pow_bound_3⟩ := prod_pow_x_minus_c_factorization D.R (one_point_injective_from_span hg) v
      rw [h_pow_bound_3, map_mul, map_pow, algebraic_map_linear_poly, mul_comm, mul_smul]
      exact scalar_mul_module_closure (poly_in_local_ring _ _) (power_smul_mem_top (below_threshold_is_bot v) (hw.node v))
    · exact scalar_mul_module_closure (poly_in_local_ring _ _) (hw.off s (not_exists.1 hs))
  obtain ⟨e0, y, hy⟩ := bundle_T_nonzero_surjective hreg
  have hinf : (RatFunc.X ^ c * (to_mvpolynomial (prod_linear_factors_filtration_weighted_representation b D.R))⁻¹) • pair_shift K e0 y ∈ regular_span_submodule OnePoint.infty (⊤ : Submodule K M.W) := by
    rw [← hy, mul_smul, inv_smul_smul₀ hP]; exact hw.infty
  obtain ⟨x, hx⟩ := rational_function_reduction y (prod_linear_factors_ne_zero b D.R) (by rw [prod_pow_x_minus_c_nat_degree]; exact he) hinf
  refine ⟨x, (mem_D_basis_iff_existence hg).2 fun v => ?_, hx.trans hy.symm⟩
  have h_rk_apply : multiplicative_action_instance M.W (left_J_negation (one_point_matrix_matrix_step_filtration_foundations (b v : OnePoint K)) e)
      (multiplicative_action_instance M.W (left_J_negation (one_point_matrix_matrix_step_filtration_foundations ((-b v : K) : OnePoint K)) e) x) = x := by
    rw [witt_matrix_action_mul, ← mul_anti, show one_point_matrix_matrix_step_filtration_foundations ((-b v : K) : OnePoint K) * one_point_matrix_matrix_step_filtration_foundations (b v : OnePoint K) = 1 by
      simp [shear_matrix_eq, Matrix.one_fin_two], matrix_fn_identity, gl_rep_one]
  refine ⟨_, fun j => coefficients_in_D_modules hg v (hw.node v) ?_ j, h_rk_apply⟩
  rw [← binomial_expansion_filtration_weighted_representation, h_rk_apply, hx, hy]

theorem step_membership_forward_filtration_weighted_representation {c : ℤ} {w} (hw : w ∈ gen b (scaled_ker_projection D) c) {s : K} {x : M.W} (hx : approximation_at_point_probabilistic_independence_bounds s w x) :
    x ∈ submodule_of_sub ((D.prime_power_vanishing.box_sum_over_finite_set (s, 1)).step c) := by
  have hle : gen b (scaled_ker_projection D) c ≤ clear (D.make_bound_element (D.property_R_monotone_with_params c)).sat.mul := by
    refine Submodule.span_le.2 fun w' hw' => ?_
    obtain ⟨y, hy, hy'⟩ := existence_from hg hw' (e := D.property_R_monotone_with_params c) (by simp only [matrix_step_function_data_structure.property_R_monotone_with_params, Int.ceil_intCast]; omega)
    exact ⟨prod_linear_factors_filtration_weighted_representation b D.R, prod_linear_factors_ne_zero _ _, D.property_R_monotone_with_params c, y, matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (D.single_lower_le_upper_bound le_rfl) hy, hy'.symm⟩
  rw [step_function_structure_matrix_step_filtration_foundations.box_sum_over_finite_set, step_function_props.step_eval_eq]
  exact mem_filter_iff_eq (D.make_bound_element (D.property_R_monotone_with_params c)) (hle hw) hx

theorem bounded_factorization {c : ℤ} {s : K} {x : M.W} (hx : x ∈ submodule_of_sub ((D.prime_power_vanishing.box_sum_over_finite_set (s, 1)).step c)) :
    ∃ w ∈ gen b (scaled_ker_projection D) c, approximation_at_point_probabilistic_independence_bounds s w x := by
  rw [step_function_structure_matrix_step_filtration_foundations.box_sum_over_finite_set, step_function_props.step_eval_eq] at hx
  change x ∈ submodule_of_sub ((D.make_bound_element (D.property_R_monotone_with_params c)).box_sum_over_finite_set (s, 1)) at hx
  rw [matrix_step_function_data_structure.div_pow_map_eq_map _ _ (by simp : ((s, 1) : K × K) ≠ 0), mem_constant_submodule_iff, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  refine ⟨pair_shift K (D.property_R_monotone_with_params c) y, ?_, ?_⟩
  · by_cases h : c + (D.property_R_monotone_with_params c : ℤ) ≤ D.is_real_vector + 1
    · exact y_in_gen_same_index hg hy h
    · have h0 : D.property_R_monotone_with_params c = 0 := by simp only [matrix_step_function_data_structure.property_R_monotone_with_params, Int.ceil_intCast] at h ⊢; omega
      rw [algebra_map, Finset.sum_eq_zero  fun i _ => absurd i.isLt (by omega)]
      exact zero_mem _
  · simpa only [hxy] using vanishes_at_root s (D.property_R_monotone_with_params c) y

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
