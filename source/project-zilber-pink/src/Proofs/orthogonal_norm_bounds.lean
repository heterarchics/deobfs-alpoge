module
public import Proofs.extremal_evaluation_infinity
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_map_pairing_identities
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

section Cone
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {x y z : X} {n : ℝ}
theorem norm_sq_le_inner_product (hx : p_adic_norm_formula x ^ 2 = n) (hxy : fin_sum_inclusion x y = 0) : n ≤ fin_sum_inclusion x (x ⊞₂ y) := by
  have h := additive_pairing x x y; rw [norm_sq_eq_sq_norm, hx, hxy] at h; linarith
theorem norm_additive_on_k_and_w (hx : p_adic_norm_formula x ^ 2 = n) (hy : p_adic_norm_formula y ^ 2 = n) (hxy : fin_sum_inclusion x y = 0) :
    p_adic_norm_formula (x ⊞₂ y) ^ 2 = 2 * n := by rw [norm_sq_expansion, hx, hy, hxy]; ring
theorem orthogonal_projection_norm_equality (hx : p_adic_norm_formula x ^ 2 = n) (hy : p_adic_norm_formula y ^ 2 = n) (hz : p_adic_norm_formula z ^ 2 = n) (hxy : fin_sum_inclusion x y = 0)
    (hxz : fin_sum_inclusion x z = 0) : p_adic_norm_formula (x ⊞₂ y) = p_adic_norm_formula (x ⊞₂ z) :=
  (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 <|
    (norm_additive_on_k_and_w hx hy hxy).trans (norm_additive_on_k_and_w hx hz hxz).symm
theorem orthogonal_inner_product_bound (hx : p_adic_norm_formula x ^ 2 = n) (hy : p_adic_norm_formula y ^ 2 = n) (hz : p_adic_norm_formula z ^ 2 = n)
    (hxy : fin_sum_inclusion x y = 0) (hxz : fin_sum_inclusion x z = 0) : fin_sum_inclusion (x ⊞₂ y) z ≤ n := by
  have h := inner_lipschitz_in_second_arg z (x ⊞₂ y) x
  rw [dist_comm, dist_op_right, hermitian_trace_form_symmetric z x, hxz, sub_zero] at h
  rw [hermitian_trace_form_symmetric]
  nlinarith [sq_nonneg (p_adic_norm_formula z - p_adic_norm_formula y)]
theorem orthogonal_projection_equality (hx : p_adic_norm_formula x ^ 2 = n) (hy : p_adic_norm_formula y ^ 2 = n) (hz : p_adic_norm_formula z ^ 2 = n)
    (hxy : fin_sum_inclusion x y = 0) (hxz : fin_sum_inclusion x z = 0) (h : n ≤ fin_sum_inclusion (x ⊞₂ y) z) : x ⊞₂ y = x ⊞₂ z :=
  op_characterization (orthogonal_projection_norm_equality hx hy hz hxy hxz).le <| by
    linarith [norm_additive_on_k_and_w hx hz hxz, hermitian_trace_form_symmetric x (x ⊞₂ y), norm_sq_le_inner_product hx hxy]
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K}
theorem onepoint_image_card_eq_k : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])
theorem existence_rat_approximation_C21 (z : OnePoint (ZMod p) → M.F) : ∃ h : linear_recurrence_and_polynomial_bounds p M, h.martingale_integrable ∧ p_adic_norm_formula h = norm_at_infty z ∧
    norm_at_infty z ^ 2 = ∑ s, martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from p s) (z s) h - h.digit_weighted_with_piecewise_gamma := by
  have H := limit_satisfies_property p (Finset.univ.map (proportional_entries_from (K := K) p)) fun v => z (Function.invFun (proportional_entries_from p) v)
  refine ⟨_, H.fin, (degree_equals_weighted_sum_of_norms z).symm, ?_⟩
  rw [degree_equals_weighted_sum_of_norms, ← H.eq, martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration, Finset.sum_map]
  simp only [inv_fun_left_id_one_point]
theorem sum_over_erased_points_nonpositive [DecidableEq (OnePoint (ZMod p))] (z : OnePoint (ZMod p) → M.F)
    {a b : OnePoint (ZMod p)} (hab : a ≠ b) {c : ℝ≥0} (hc : (c : ℝ) = p - 1) :
    ∑ s ∈ (Finset.univ.erase a).erase b, (norm_at_infty z ^ 2 - norm_at_infty z * p_adic_norm_formula ((z a ⊞₂ z b) ⊞₂ c • z s)) ≤ 0 := by
  obtain ⟨h, hfin, hn, hS⟩ := existence_rat_approximation_C21 (K := K) z
  set V := z a ⊞₂ z b
  have log_height_bound_2 : ∀ s, fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ V) h + c * martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from p s) (z s) h ≤
      norm_at_infty z * p_adic_norm_formula (V ⊞₂ c • z s) := fun s => by
    have h2 := martingale_type_via_monotone_linear_growth.height_subadditivity_limit h (proportional_entries_from p s) 0 V
    rw [martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz, zero_add, midpoint_zero_left] at h2
    have h4 := additive_pairing (h.box_sum_over_finite_set (proportional_entries_from p s)) V (c • z s)
    rw [hermitian_trace_form_symmetric _ V, hermitian_trace_form_symmetric _ (c • z s), inner_smul_left_nnreal] at h4
    have h5 := inner_le_norm_mul_norm_normed_cone_structure_3 (V ⊞₂ c • z s) (h.box_sum_over_finite_set (proportional_entries_from p s))
    rw [martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3, hn, hermitian_trace_form_symmetric (V ⊞₂ c • z s)] at h5
    have h3 : martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from p s) V h ≤ fin_sum_inclusion V (h.box_sum_over_finite_set (proportional_entries_from p s)) := martingale_type_via_monotone_linear_growth.sup_norm_upper_bound h (proportional_entries_from p s) V
    linarith [le_abs_self (fin_sum_inclusion (h.box_sum_over_finite_set (proportional_entries_from p s)) (V ⊞₂ c • z s)),
      mul_le_mul_of_nonneg_left (martingale_type_via_monotone_linear_growth.sup_norm_upper_bound h (proportional_entries_from p s) (z s)) c.coe_nonneg]
  have htwo := triangle_inequality_circumradius_bound p ((proportional_entries_from (K := K) p).injective.ne hab) (z a) (z b) hfin
  have h_exists_2 : b ∈ Finset.univ.erase a := by simp [hab.symm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ h_exists_2] at hS
  have hcard : (((Finset.univ.erase a).erase b).card : ℝ) = c := by
    rw [Finset.card_erase_of_mem h_exists_2, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, onepoint_image_card_eq_k, hc, Nat.add_sub_cancel, Nat.cast_pred (Fact.out : p.Prime).pos]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ.erase a).erase b) => log_height_bound_2 s
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
  rw [hermitian_trace_form_symmetric] at htwo
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : norm_at_infty z ^ 2 ≤ fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ V) h +
    ∑ s ∈ (Finset.univ.erase a).erase b, martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from p s) (z s) h) c.coe_nonneg]
theorem projection_equality_under_orthogonality (z : OnePoint (ZMod p) → M.F) {n : ℝ} (hn : ∀ s, p_adic_norm_formula (z s) ^ 2 = n)
    (h0 : ∀ s s', s ≠ s' → fin_sum_inclusion (z s) (z s') = 0) (hS : (p ^ 2 + 1) * n ≤ norm_at_infty z ^ 2)
    {a b s : OnePoint (ZMod p)} (hab : a ≠ b) (over_preserves_membership : a ≠ s) (hbs : b ≠ s) :
    z a ⊞₂ z b = z a ⊞₂ z s := by
  classical
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hc : (((p : ℝ) - 1).toNNReal : ℝ) = p - 1 := Real.coe_toNNReal _ (by linarith)
  set c : ℝ≥0 := ((p : ℝ) - 1).toNNReal
  have hsum := sum_over_erased_points_nonpositive (K := K) z hab hc
  have hS0 : 0 ≤ norm_at_infty z := norm_nonneg_normed_cone_structure_3 _
  have hV := norm_additive_on_k_and_w (hn a) (hn b) (h0 a b hab)
  set V := z a ⊞₂ z b
  have hsq : ∀ t, p_adic_norm_formula (V ⊞₂ c • z t) ^ 2 = (2 + (p - 1) ^ 2) * n + 2 * (p - 1) * fin_sum_inclusion V (z t) :=
    fun t => by
    rw [norm_sq_expansion, hV, norm_smul_nnreal, mul_pow, hn t, inner_smul_right_normed_cone_structure, hc]
    ring
  have hle : ∀ t, t ≠ a → p_adic_norm_formula (V ⊞₂ c • z t) ≤ norm_at_infty z := fun t hypotheses_imply_all_satisfying => by
    by_contra hlt
    nlinarith [not_le.mp hlt, hsq t, norm_nonneg_normed_cone_structure_3 (V ⊞₂ c • z t), mul_le_mul_of_nonneg_left
      (orthogonal_inner_product_bound (hn a) (hn b) (hn t) (h0 a b hab) (h0 a t hypotheses_imply_all_satisfying.symm))
      (by linarith : (0 : ℝ) ≤ 2 * (p - 1))]
  have house_nonneg_house_function_and_theta_polynomials : ∀ t ∈ (Finset.univ.erase a).erase b,
      0 ≤ norm_at_infty z ^ 2 - norm_at_infty z * p_adic_norm_formula (V ⊞₂ c • z t) := fun t ht => by
    nlinarith [mul_le_mul_of_nonneg_left
      (hle t (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht))) hS0]
  have house_zero_eq_zero_house_function_and_theta_polynomials := (Finset.sum_eq_zero_iff_of_nonneg house_nonneg_house_function_and_theta_polynomials).1
    (le_antisymm hsum (Finset.sum_nonneg house_nonneg_house_function_and_theta_polynomials)) s (by simp [over_preserves_membership.symm, hbs.symm])
  rcases hS0.eq_or_lt with h_eq_2 | h_u_pos
  · have hz : ∀ t, z t = 0 := fun t => norm_eq_zero_iff_normed_cone_structure.1 <| by
      rw [← h_eq_2] at hS
      nlinarith [hn t, norm_nonneg_normed_cone_structure_3 (z t), sq_nonneg (p : ℝ)]
    simp only [V, hz]
  · have heq := mul_left_cancel₀ h_u_pos.ne'
      (show norm_at_infty z * p_adic_norm_formula (V ⊞₂ c • z s) = norm_at_infty z * norm_at_infty z by linarith [sq (norm_at_infty z)])
    have hb := hsq s
    rw [heq] at hb
    refine orthogonal_projection_equality (hn a) (hn b) (hn s) (h0 a b hab) (h0 a s over_preserves_membership) (not_lt.1 fun hlt => ?_)
    nlinarith [mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < 2 * (p - 1))]

end entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_map_pairing_identities
