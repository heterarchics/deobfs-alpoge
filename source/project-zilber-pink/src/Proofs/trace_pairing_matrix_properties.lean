import Proofs.quadratic_form_bounded_approx
import Proofs.rational_bounded_decomposition
import Proofs.quadratic_form_lattice_transform
import Proofs.group_action_finite_index
import Proofs.matrix_tor_preserves

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.B
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L
open automorphic_forms_lie_algebra (group_action_separation_structure)
open automorphic_forms_lie_algebra.B (continuous_linear_map_pi_proj low_level_map_evaluation_maps_and_complement_decomposition_3 rho_map_preserves_commutator rho_linear_map_injective commutator_embed_embed rho_z_commute z_map_self_commute embed_rational_commutes_with_toR embed_weight_rational_commutes_with_toR)
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct cast_to_complex toR int_matrix_to_real_matrix_quadratic_form_bounds anti_commutes_with_J period_domain_axiom_holds_matrix_quadratic_form_bounds gl_secondary_theorem)
open approximation_growth_bounds (growth_param_conditions E Le)
open matrix_determinant_diophantine_approximation (evaluation_norm_bound transformed_trace_formula)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g m R : ℕ} (c : group_action_separation_structure D.L D.y₀ g m) {y v : vec_2 D.n ℝ} {σ : triplet_structure g}
section
variable (K : Type) [Field K] [CharZero K]
def list_to_fin_function : sq_matrix D.n K := of fun i j => ((c.ρ i * c.ρ j).trace : ℚ)
def alternating_bilinear_form_siegel_parabolic_covering : sq_matrix D.n K := (transpose_relation D.L K)⁻¹ * list_to_fin_function c K
variable {K}
theorem pairing_via_trace_product (x x' : vec_2 D.n K) : x ⬝ᵥ list_to_fin_function c K *ᵥ x' = (continuous_linear_map_pi_proj K c x * continuous_linear_map_pi_proj K c x').trace := by
  rw [automorphic_forms_lie_algebra.B.rho_linear_map_apply, automorphic_forms_lie_algebra.B.rho_linear_map_apply, Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul, dotProduct, mulVec, Finset.mul_sum, list_to_fin_function,
    of_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show (c.ρ i).map (Rat.cast : ℚ → K) * (c.ρ j).map Rat.cast = (c.ρ i * c.ρ j).map Rat.cast from
    (Matrix.map_mul (f := Rat.castHom K)).symm, show ((c.ρ i * c.ρ j).map (Rat.cast : ℚ → K)).trace = ((c.ρ i * c.ρ j).trace : ℚ) from
    (AddMonoidHom.map_trace (Rat.castHom K) _).symm]
  ring
theorem trace_matrix_symmetric : (list_to_fin_function c K)ᵀ = list_to_fin_function c K := Matrix.ext fun i j => congrArg Rat.cast (trace_mul_comm _ _)
theorem ad_L_antisymmetry (x : vec_2 D.n K) : (ad D.L K x)ᵀ * list_to_fin_function c K = -(list_to_fin_function c K * ad D.L K x) := matrix_bilinear_form_injective fun u v => by
  rw [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, pairing_via_trace_product, pairing_via_trace_product, rho_map_preserves_commutator, rho_map_preserves_commutator,
    sub_mul, mul_sub, trace_sub, trace_sub, neg_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle (continuous_linear_map_pi_proj K c u) (continuous_linear_map_pi_proj K c v)]
theorem inverse_times_normalized_gives_trace : transpose_relation D.L K * alternating_bilinear_form_siegel_parabolic_covering c K = list_to_fin_function c K := mul_nonsing_inv_cancel_left _ _ (M_nonsingular D.mem).isUnit
theorem left_cancellation_monotonicity_growth_bounds {A B : sq_matrix D.n K} (h : transpose_relation D.L K * A = transpose_relation D.L K * B) : A = B :=
  ((isUnit_iff_isUnit_det _).2 (M_nonsingular D.mem).isUnit).mul_left_cancel h
theorem normalized_trace_commutes_with_ad (x : vec_2 D.n K) : alternating_bilinear_form_siegel_parabolic_covering c K * ad D.L K x = ad D.L K x * alternating_bilinear_form_siegel_parabolic_covering c K := left_cancellation_monotonicity_growth_bounds (by
  linear_combination (norm := noncomm_ring) inverse_times_normalized_gives_trace (K := K) c * ad D.L K x + ad_L_antisymmetry c x - ad_transpose_anti_commute (L := D.L) x * alternating_bilinear_form_siegel_parabolic_covering c K +
    (ad D.L K x)ᵀ * inverse_times_normalized_gives_trace (K := K) c)
theorem central_element_ad_action {e : sq_matrix D.n K} (h : ∀ x, e * ad D.L K x = ad D.L K x * e) (x : vec_2 D.n K) : ad D.L K (e *ᵥ x) = e * ad D.L K x :=
  mulVec_injective (funext fun z => by
    change _ *ᵥ z = _ *ᵥ z
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, ← h, ← mulVec_mulVec, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie z, mulVec_neg, neg_neg])
theorem central_element_transpose_relation {e : sq_matrix D.n K} (h : ∀ x, e * ad D.L K x = ad D.L K x * e) : eᵀ * transpose_relation D.L K = transpose_relation D.L K * e := matrix_bilinear_form_injective fun u v => by
  rw [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, ← mulVec_mulVec, ad_trace_bilinear_form, ad_trace_bilinear_form, central_element_ad_action h, central_element_ad_action h, h, mul_assoc]
end
theorem base_change_rational_to_real : map_to_real_x (alternating_bilinear_form_siegel_parabolic_covering c ℚ) = alternating_bilinear_form_siegel_parabolic_covering c ℝ := left_cancellation_monotonicity_growth_bounds (by
  rw [inverse_times_normalized_gives_trace, show transpose_relation D.L ℝ = map_to_real_x (transpose_relation D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← rat_det_mul, inverse_times_normalized_gives_trace]; rfl)
theorem commute_scaled_matrix (y : vec_2 D.n ℝ) : (alternating_bilinear_form_siegel_parabolic_covering c ℝ)ᵀ * neg_j_times_tau D.L y = neg_j_times_tau D.L y * alternating_bilinear_form_siegel_parabolic_covering c ℝ := by
  rw [neg_j_times_tau, left_mult_conjugation]
  linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -central_element_transpose_relation (normalized_trace_commutes_with_ad (K := ℝ) c) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) -
    (2 : ℝ) • (transpose_relation D.L ℝ * (normalized_trace_commutes_with_ad c y * ad D.L ℝ y + ad D.L ℝ y * normalized_trace_commutes_with_ad c y))
theorem quadratic_form_identity_monotonicity_growth_bounds (h : y ∈ D.X) (v : vec_2 D.n ℝ) : v ⬝ᵥ (neg_j_times_tau D.L y * alternating_bilinear_form_siegel_parabolic_covering c ℝ) *ᵥ v = -(continuous_linear_map_pi_proj ℝ c (left_mult_conjugation D.L y *ᵥ v) * continuous_linear_map_pi_proj ℝ c v).trace := by
  rw [neg_j_times_tau, ← commutes_simultaneous_diagonalization_lie (X_mem_domain_of_L h), neg_mul, mul_assoc, inverse_times_normalized_gives_trace, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec v,
    vecMul_transpose, pairing_via_trace_product]
open scoped MatrixOrder in
theorem hensel_lemma_holds {ι : Type} [Fintype ι] [DecidableEq ι] {P N : Matrix ι ι ℝ} (p : P.PosSemidef) (n : N.PosSemidef) : 0 ≤ (N * P).trace := by
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 n.nonneg
  rw [mul_assoc, trace_mul_comm]
  exact (p.mul_mul_conjTranspose_same A).trace_nonneg
theorem outer_product_property (v : vec_2 D.n ℝ) : anti_commutes_with_J (continuous_linear_map_pi_proj ℝ c v) := by simpa using automorphic_forms_lie_algebra.U.closure_transfer_across_spans (c := c) gl_secondary_theorem v 0
theorem scaled_matrix_possemidef (h : y ∈ D.X) (o : c.morphism_compatibility_structure σ y) : (neg_j_times_tau D.L y * alternating_bilinear_form_siegel_parabolic_covering c ℝ).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, show (neg_j_times_tau D.L y)ᵀ = _ from (posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L h)).1, commute_scaled_matrix]
  have p := ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 σ o.1.1).2.2.1
  have := hensel_lemma_holds p.inv.transpose.posSemidef (p.posSemidef.conjTranspose_mul_mul_same (continuous_linear_map_pi_proj ℝ c v))
  rw [mul_assoc _ _ (continuous_linear_map_pi_proj ℝ c v), mul_assoc, conjTranspose_eq_transpose_of_trivial, matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.val_adjugate period_domain_axiom_holds_matrix_quadratic_form_bounds o.1.1 (outer_product_property c v),
    automorphic_forms_lie_algebra.U.coefficient_true_branch period_domain_axiom_holds_matrix_quadratic_form_bounds o, neg_mul, trace_neg] at this
  rwa [star_trivial, quadratic_form_identity_monotonicity_growth_bounds c h]
theorem card_bound_by_E (b : growth_param_conditions R) (h : g ≤ R) : Fintype.card (fin_g_coproduct g) ≤ E 1 R := approximation_growth_bounds.le_one_of_le_enum b (by
  simpa using (Le.add (.le_of_le_R h) (.le_of_le_R h) : Le 99 R _))
theorem matrix_entry_bound_diophantine_approximation_bounds_7.transpose_2 {ι : Type} [Fintype ι] {j : ℕ} {A : Matrix ι ι ℚ} (b : growth_param_conditions R) (l : Fintype.card ι ≤ R) (h : matrix_entry_bound_diophantine_approximation_bounds_7 j R A) :
    bounded_at_level (j + 3) R A.trace := bounded_at_level.height_sum_le_bounded_arithmetic_instances_3 b (.le_of_le_R l) fun i => h i i
variable {c}
theorem specific_trace_property (lin : bounded_coefficient_growth) (n : witt_congruence_pair D R) (s : coefficients_bounded_by_fast_growing_bounds_algebraic c R) : matrix_entry_bound_diophantine_approximation_bounds_7 11 (E 2 R) (alternating_bilinear_form_siegel_parabolic_covering c ℚ) := by
  obtain ⟨b, ⟨n1, shift_two⟩, -⟩ := n
  have l : Fintype.card (Fin D.n) ≤ R := by simpa using n1
  have k : ∀ i, matrix_entry_bound_diophantine_approximation_bounds_7 0 R ((D.L.c i).map (Int.cast : ℤ → ℚ)) := fun i x y => .le_of_le_R (integer_is_bounded (shift_two i x y) (lt_of_lt_of_le (by norm_num) b)) le_rfl
  obtain ⟨G, g1, g2⟩ := lin _ _ (E 1 R) (transpose_relation D.L ℚ) (b.E 1) (approximation_growth_bounds.le_R_implies_le_E 1 l) (approximation_growth_bounds.le_R_implies_le_E 1 l) fun i j => by
    convert bounded_at_level.approximate_function (k := 0) b (((k i).mul b l (k j)).transpose_2 b l) using 1
    simp [transpose_relation, trace, mul_apply]
  have u := (M_nonsingular (R := ℚ) D.mem).isUnit
  rw [approximation_growth_bounds.E_add_cancel] at g2
  rw [alternating_bilinear_form_siegel_parabolic_covering, inv_eq_left_inv (B := G) (left_cancellation_monotonicity_growth_bounds (by rw [← mul_assoc, g1, mul_one]))]
  have r : ∀ i, matrix_entry_bound_diophantine_approximation_bounds_7 0 (E 2 R) (c.ρ i) := fun i x y => .le_of_le_R (s.2.2.1 i x y) (approximation_growth_bounds.E_geq_R_monotone_lower_bound _ _)
  exact matrix_entry_bound_diophantine_approximation_bounds_7.mul (b.E 2) (approximation_growth_bounds.le_R_implies_le_E 2 l) (fun i j => .le_of_le_R (g2 i j) le_rfl) fun i j =>
    ((r i).mul (b.E 2) (approximation_growth_bounds.up (card_bound_by_E b s.1)) (r j)).transpose_2 (b.E 2) (approximation_growth_bounds.up (card_bound_by_E b s.1))
theorem D_satisfies_property_2 (b : growth_param_conditions R) (h : g ≤ R) {A : matrix_over g ℚ} (a : ∀ i j, rational_bounded_by R (A i j)) : matrix_determinant_diophantine_approximation.data_structure_height_bounds_and_theta_series_approximation (E 2 R) A :=
  ⟨∏ p : fin_g_coproduct g × fin_g_coproduct g, (A p.1 p.2).den, Finset.prod_pos fun _ _ => Rat.den_pos _, (Finset.prod_le_pow_card _ _ R fun p _ => (a _ _).2).trans
    (approximation_growth_bounds.approximate_function b (by
      rw [Finset.card_univ, Fintype.card_prod]
      exact Le.pow (.le_of_le_R (approximation_growth_bounds.E_geq_R_monotone_lower_bound _ _)) (.mul (.le_of_le_R (card_bound_by_E b h)) (.le_of_le_R (card_bound_by_E b h))))),
    fun i j => Finset.dvd_prod_of_mem (fun p : fin_g_coproduct g × fin_g_coproduct g => (A p.1 p.2).den) (Finset.mem_univ (i, j))⟩

theorem cocycle_image_convex : pseudoinverse_implies_evaluation := fun lin D g m c R n s q τ q0 bal p_lifts_to_ring => by
  have b := n.1
  have k_leq_R_bound := b.E 2
  have choice_q_H_pi_bound := approximation_growth_bounds.up (k := 2) (card_bound_by_E b s.1)
  choose d d0 d1 d2 using fun k => D_satisfies_property_2 b s.1 (s.2.2.2 k)
  choose Z one_point_weighted_sum_probabilistic_independence_bounds using fun k => matrix_determinant_diophantine_approximation.T.clear (d2 k)
  have int_to_real_matrix_map : ∀ k, int_matrix_to_real_matrix_quadratic_form_bounds (Z k) = low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c (Pi.single k (d k)) := fun k => by
    rw [← matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.toR_jacobian_eq, show matrix_quadratic_form_bounds.omega_is_good (Z k) = _ from one_point_weighted_sum_probabilistic_independence_bounds k, matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.toR_map_smul, low_level_map_evaluation_maps_and_complement_decomposition_3, Fintype.linearCombination_apply_single, Rat.cast_natCast]
    rfl
  refine ⟨_, le_rfl, ⟨⟨by simp, rfl, fun x => by simp, fun y hy => by rwa [show Matrix.map _ _ = _ from coe_matrix_one, one_mulVec]⟩, mul_one _,
    ⟨1, one_pos, le_trans (by norm_num) (b.E 3), fun i j => by rw [one_apply]; split_ifs <;> simp⟩,
    fun k => (D_satisfies_property_2 b s.1 (s.2.2.1 k)).imp fun _ h => ⟨h.1, approximation_growth_bounds.up h.2.1, h.2.2⟩, by exact_mod_cast q0⟩,
    fun x x' _ _ => ⟨outer_product_property c x, (rho_map_preserves_commutator c x x').symm⟩, ⟨low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c c.t, Set.range Z, ?_, ?_, fun y hy => ⟨(p_lifts_to_ring y hy.1).1.1, (p_lifts_to_ring y hy.1).2⟩⟩,
    fun y hy v _ => ⟨fun p => by rw [matrix_determinant_diophantine_approximation.R.quadratic_form_evaluation_diophantine_bounded_representation hy.1 p, Rat.cast_natCast]; exact bal y hy.1 v p, fun e => ?_⟩⟩
  · rw [← Finset.univ_sum_single c.t, map_sum]
    refine sum_mem fun k _ => Set.mem_of_eq_of_mem ?_ (Submodule.smul_mem _ (c.t k / d k) (Submodule.subset_span ⟨_, ⟨k, rfl⟩, int_to_real_matrix_map k⟩))
    rw [← map_smul, ← Pi.single_smul, smul_eq_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (d0 k).ne')]
  · rintro _ ⟨k, rfl⟩
    refine ⟨?_, matrix_determinant_diophantine_approximation.R.integrality_iff_after_embedding.1 (by simpa [int_to_real_matrix_map] using automorphic_forms_lie_algebra.U.closure_transfer_across_spans (c := c) gl_secondary_theorem 0 _), ?_, fun x _ => by rw [int_to_real_matrix_map]; exact rho_z_commute c _ x⟩
    · have a : matrix_entry_bound_diophantine_approximation_bounds_7 1 (E 2 R) (matrix_quadratic_form_bounds.omega_is_good (Z k)) := (show matrix_quadratic_form_bounds.omega_is_good (Z k) = _ from one_point_weighted_sum_probabilistic_independence_bounds k) ▸ matrix_entry_bound_diophantine_approximation_bounds_7.smul (.le_of_le_R (B := d k) ⟨by simp, d0 k⟩ (d1 k))
        fun i j => .le_of_le_R (s.2.2.2 k i j) (approximation_growth_bounds.E_geq_R_monotone_lower_bound _ _)
      have j : matrix_entry_bound_diophantine_approximation_bounds_7 1 (E 2 R) (J (Fin g) ℚ) := by
        rintro (i | i) (j | j)
        exacts [bounded_at_level.ite_bound False .one_2, (matrix_entry_bound_diophantine_approximation_bounds_7.one_2 i j).neg_2, matrix_entry_bound_diophantine_approximation_bounds_7.one_2 i j, bounded_at_level.ite_bound False .one_2]
      have := (neg_le_abs _).trans (bounded_implies_abs_le (bounded_at_level.approximate_function b ((((j.mul k_leq_R_bound choice_q_H_pi_bound fun x y => a y x).mul k_leq_R_bound choice_q_H_pi_bound j.mono).mul k_leq_R_bound choice_q_H_pi_bound a.mono).transpose_2 k_leq_R_bound choice_q_H_pi_bound)))
      rw [← Int.cast_le (R := ℚ), transformed_trace_formula, Int.cast_neg, ← matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.int_to_rat_trace_commutes, matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.int_to_rat_mul, matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.int_to_rat_mul, matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.int_to_rat_mul,
        matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.intEmbed_symplectic_form, Int.cast_natCast]
      exact this
    · rintro _ ⟨k', rfl⟩
      exact matrix_determinant_diophantine_approximation.R.matrix_injective_from_charpoly (by rw [matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.determinant_mul_lie_lattice_entry_bounds, matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.determinant_mul_lie_lattice_entry_bounds, int_to_real_matrix_map, int_to_real_matrix_map]; exact z_map_self_commute c _ _)
  · have p := posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L hy.1)
    have := matrix_determinant_diophantine_approximation.R.trace_scaling_relation p (scaled_matrix_possemidef c hy.1 (p_lifts_to_ring y hy.1)) v
    rw [quadratic_form_identity_monotonicity_growth_bounds c hy.1, left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, e, mulVec_zero, smul_zero, add_zero, ← sq,
      nonsing_inv_mul_cancel_left _ _ p.det_pos.ne'.isUnit, ← base_change_rational_to_real,
      show (map_to_real_x (alternating_bilinear_form_siegel_parabolic_covering c ℚ)).trace = ((alternating_bilinear_form_siegel_parabolic_covering c ℚ).trace : ℚ) from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (le_abs_self _).trans (bounded_implies_abs_le (bounded_at_level.approximate_function b
      ((specific_trace_property lin n s).transpose_2 k_leq_R_bound (approximation_growth_bounds.le_R_implies_le_E 2 (by simpa using n.2.1.1)))))) (matrix_determinant_diophantine_approximation.R.bounded_pairwise_distance hy.1 v))

end fast_growing_bounds_algebraic.B
