module

public import Proofs.equivariant_matroid_morphism
public import Proofs.admissible_valuation_limit

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N T : Finset (OnePoint K)} {z z' : OnePoint K → weight_support_and_adic_conditions M} {n n' : ℝ} {w w' : linear_recurrence_and_polynomial_bounds p M}

structure pairwise_separated_equal_norm (N : Finset (OnePoint K)) (z : OnePoint K → weight_support_and_adic_conditions M) (n : ℝ) : Prop where
  H_dominates_image : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (z a) (z b)
  norm : ∀ a ∈ N, norm_from_origin (z a) = n
omit [Infinite K] in
theorem pairwise_separated_equal_norm.mono (h : pairwise_separated_equal_norm N z n) (hT : T ⊆ N) : pairwise_separated_equal_norm T z n :=
  ⟨fun a ha b hb => h.H_dominates_image a (hT ha) b (hT hb), fun a ha => h.norm a (hT ha)⟩

theorem pairwise_separated_equal_norm.pairwise_separated_sum_bound (h : pairwise_separated_equal_norm N z n) (h2 : 2 ≤ N.card) : norm_from_origin (limit_under_at_top_construction p N z) ≤ (N.card - 2) * n := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card from h2)
  have sub : ({a, b} : Finset (OnePoint K)) ⊆ N := by simp [Finset.insert_subset_iff, ha, hb]
  set u : OnePoint K → weight_support_and_adic_conditions M := fun v => if v ∈ ({a, b} : Finset (OnePoint K)) then z v else 0 with hu
  have zero : limit_of_frobenius_twists p N u a = 0 := by
    rw [extend_finset_zero p u a sub fun v _ boolean_component_weight => ite_eq_right boolean_component_weight, agg_pair_eq_binary_op p u a hab]
    simpa [hu, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair] using h.H_dominates_image a ha b hb hab
  have realized_L_lipschitz := dist_agg_le_sum_dist p N z u a
  rw [zero, ← Finset.sum_sdiff sub] at realized_L_lipschitz
  have h₁ : ∑ v ∈ N \ {a, b}, dist (z v) (u v) = (N.card - 2) * n := by
    rw [Finset.sum_congr rfl (g := fun _ => n) fun v boolean_component_weight => ?_, Finset.sum_const, Finset.card_sdiff_of_subset sub,
      Finset.card_pair hab, nsmul_eq_mul, Nat.cast_sub h2, Nat.cast_ofNat]
    rw [Finset.mem_sdiff] at boolean_component_weight
    rw [hu]
    exact (congrArg (dist (z v)) (ite_eq_right boolean_component_weight.2)).trans (h.norm v boolean_component_weight.1)
  have h₂ : ∑ v ∈ ({a, b} : Finset (OnePoint K)), dist (z v) (u v) = 0 :=
    Finset.sum_eq_zero fun v boolean_component_weight => dist_eq_zero.2 (ite_eq_left boolean_component_weight).symm
  rw [invariant_under_point p N z a]
  change dist _ _ ≤ _
  linarith

theorem bilinear_form_bound_probabilistic_independence_bounds {a b : OnePoint K} (hab : a ≠ b) {x y : weight_support_and_adic_conditions M} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x y) {ξ : linear_recurrence_and_polynomial_bounds p M}
    (hξ : ξ.martingale_integrable) : transcendental_extension_transcendental_valuation_approximation_2.congruence_bound a x ξ + transcendental_extension_transcendental_valuation_approximation_2.congruence_bound b y ξ ≤ ξ.sup_value := by
  have h₁ := triangle_inequality_bound_probabilistic_independence_bounds p hab x y hξ
  have h₀ : transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self (chain_threshold_structure.iterated_frobenius K p) (0 : weight_support_and_adic_conditions M) = 0 := by
    simpa using transcendental_extension_transcendental_valuation_approximation_2.lift_commutes_with_smul (Λ := chain_threshold_structure.iterated_frobenius K p) (0 : weight_support_and_adic_conditions M) 0
  rw [show x ⊞₂ y = 0 from h, h₀, inner_zero_left_normed_cone_structure_2] at h₁
  linarith

theorem bilinear_form_single_bound (s : OnePoint K) (x : weight_support_and_adic_conditions M) (ξ : linear_recurrence_and_polynomial_bounds p M) : transcendental_extension_transcendental_valuation_approximation_2.congruence_bound s x ξ ≤ norm_from_origin x * norm_from_origin ξ :=
  (transcendental_extension_transcendental_valuation_approximation_2.evaluation_upper_bound_via_lattice_projection ξ s x).trans ((le_abs_self _).trans (transcendental_extension_transcendental_valuation_approximation_2.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 ξ s ▸ inner_le_norm_mul_norm_normed_cone_structure_2 _ _))

theorem smul_second_arg (a : ℝ≥0) (ξ : linear_recurrence_and_polynomial_bounds p M) : transcendental_extension_transcendental_valuation_approximation_2.sup_value (a • ξ) = a * ξ.sup_value := by
  rw [transcendental_extension_transcendental_valuation_approximation_2.sup_value, transcendental_extension_transcendental_valuation_approximation_2.norm_smul_martingale_evaluation_projection_properties, ENNReal.toReal_mul, ENNReal.coe_toReal, transcendental_extension_transcendental_valuation_approximation_2.sup_value]

structure dual_vector_structure (N : Finset (OnePoint K)) (z : OnePoint K → weight_support_and_adic_conditions M) (n : ℝ) (w : linear_recurrence_and_polynomial_bounds p M) : Prop where
  fin : w.martingale_integrable
  norm : norm_from_origin w = n
  con : ∀ v ∈ N, transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v (z v) w = n ^ 2
  dg : w.sup_value = 2 * n ^ 2
theorem dual_vector_structure.mono (h : dual_vector_structure N z n w) (hT : T ⊆ N) : dual_vector_structure T z n w :=
  ⟨h.fin, h.norm, fun v boolean_component_weight => h.con v (hT boolean_component_weight), h.dg⟩
theorem dual_vector_structure.field_extension_degree (h : dual_vector_structure N z n w) : transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration N z w = (N.card - 2) * n ^ 2 := by
  rw [transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration, Finset.sum_congr rfl h.con, Finset.sum_const, nsmul_eq_mul, h.dg]
  ring
theorem dual_vector_structure.ef (h : dual_vector_structure N z n w) {v} (boolean_component_weight : v ∈ N) (hn : norm_from_origin (z v) = n) : w.ef v = z v := by
  have h₁ := transcendental_extension_transcendental_valuation_approximation_2.evaluation_upper_bound_via_lattice_projection w v (z v)
  have h₂ := dist_sq_formula_geodesic_square_embedding (z v) (w.ef v)
  rw [h.con v boolean_component_weight] at h₁
  rw [transcendental_extension_transcendental_valuation_approximation_2.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3, hn, h.norm] at h₂
  exact (dist_le_zero.1 (by nlinarith [dist_nonneg (x := z v) (y := w.ef v)])).symm

private theorem pairwise_separated_equal_norm.frame_evaluation_at_Z (h : pairwise_separated_equal_norm N z n) (h3 : 3 ≤ N.card) (hS : norm_from_origin (limit_under_at_top_construction p N z) = (N.card - 2) * n)
    {v} (boolean_component_weight : v ∈ N) : transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v (z v) (limit_under_at_top_construction p N z) = n * norm_from_origin (limit_under_at_top_construction p N z) := by
  classical
  have H := satisfies_admissibility p N z
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < (N.erase v).card by
    rw [Finset.card_erase_of_mem boolean_component_weight]; omega)
  have haN := Finset.mem_of_mem_erase ha
  have h_b_le_n := Finset.mem_of_mem_erase hb
  have sub : ({a, b} : Finset (OnePoint K)) ⊆ N := by simp [Finset.insert_subset_iff, haN, h_b_le_n]
  have le : ∀ u ∈ N \ {a, b}, transcendental_extension_transcendental_valuation_approximation_2.congruence_bound u (z u) (limit_under_at_top_construction p N z) ≤ n * norm_from_origin (limit_under_at_top_construction p N z) := fun u hu =>
    h.norm u (Finset.mem_sdiff.1 hu).1 ▸ bilinear_form_single_bound u (z u) _
  have pair := bilinear_form_bound_probabilistic_independence_bounds hab (h.H_dominates_image a haN b h_b_le_n hab) H.fin
  have eq := H.eq
  rw [transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration, ← Finset.sum_sdiff sub, Finset.sum_pair hab] at eq
  have card : ((N \ {a, b}).card : ℝ) = N.card - 2 := by
    rw [Finset.card_sdiff_of_subset sub, Finset.card_pair hab, Nat.cast_sub (by omega), Nat.cast_ofNat]
  refine (Finset.sum_eq_sum_iff_of_le le).1 (le_antisymm (Finset.sum_le_sum le) ?_) v ?_
  · rw [Finset.sum_const, nsmul_eq_mul, card, ← mul_assoc, ← hS]
    nlinarith
  · simp [boolean_component_weight, (Finset.ne_of_mem_erase ha).symm, (Finset.ne_of_mem_erase hb).symm]

theorem pairwise_separated_equal_norm.existence_of_w_for_L (h : pairwise_separated_equal_norm N z n) (h3 : 3 ≤ N.card) (hS : (N.card - 2) * n ≤ norm_from_origin (limit_under_at_top_construction p N z)) :
    ∃ w : linear_recurrence_and_polynomial_bounds p M, dual_vector_structure N z n w := by
  have H := satisfies_admissibility p N z
  have C_times_plus_T_pow := le_antisymm (h.pairwise_separated_sum_bound (p := p) (by omega)) hS
  have pos : (0 : ℝ) < N.card - 2 := by
    have : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
    linarith
  have con := fun v boolean_component_weight => h.frame_evaluation_at_Z h3 C_times_plus_T_pow (v := v) boolean_component_weight
  have dg : (limit_under_at_top_construction p N z).sup_value = 2 * n * norm_from_origin (limit_under_at_top_construction p N z) := by
    have eq := H.eq
    rw [transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration, Finset.sum_congr rfl con, Finset.sum_const, nsmul_eq_mul, C_times_plus_T_pow] at eq
    rw [C_times_plus_T_pow]
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = ((N.card : ℝ) - 2)⁻¹ := ⟨⟨_, inv_nonneg.2 pos.le⟩, rfl⟩
  refine ⟨c • limit_under_at_top_construction p N z, H.fin.smul c, ?_, fun v boolean_component_weight => ?_, ?_⟩
  · rw [norm_smul_normed_cone_structure, C_times_plus_T_pow, hc]; field_simp
  · rw [transcendental_extension_transcendental_valuation_approximation_2.eval_smul_martingale_evaluation_projection_properties, con v boolean_component_weight, C_times_plus_T_pow, hc]; field_simp
  · rw [smul_second_arg, dg, C_times_plus_T_pow, hc]; field_simp

theorem norm_squared_inequality_probabilistic_independence_bounds_2 {ξ : linear_recurrence_and_polynomial_bounds p M} (hξ : ξ.martingale_integrable) (c : ℝ≥0) {r : ℝ} (h₁ : norm_from_origin ξ ^ 2 ≤ r)
    (h₂ : c * r ≤ transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration N z ξ) : c ^ 2 * r ≤ norm_from_origin (limit_under_at_top_construction p N z) ^ 2 := by
  have h := (satisfies_admissibility p N z).optimality_variance_bound (hξ.smul c)
  rw [transcendental_extension_transcendental_valuation_approximation_2.quadratic_form_homogeneity, norm_smul_normed_cone_structure] at h
  nlinarith [mul_le_mul_of_nonneg_left h₂ c.2, mul_le_mul_of_nonneg_left h₁ (sq_nonneg (c : ℝ)),
    sq_nonneg (dist (c • ξ) (limit_under_at_top_construction p N z))]

theorem dual_vector_structure.sum_of_scaled_weight_eq_card_minus_two_smul (hw : dual_vector_structure N z n w) (h : pairwise_separated_equal_norm N z n) (h2 : 2 ≤ N.card) :
    limit_under_at_top_construction p N z = ((N.card - 2 : ℕ) : ℝ≥0) • w := by
  have hc : (((N.card - 2 : ℕ) : ℝ≥0) : ℝ) = N.card - 2 := by rw [NNReal.coe_natCast, Nat.cast_sub h2, Nat.cast_ofNat]
  refine ((satisfies_admissibility p N z).coatom_maximality (hw.fin.smul _) ?_).symm
  rw [transcendental_extension_transcendental_valuation_approximation_2.quadratic_form_homogeneity, norm_smul_normed_cone_structure, hc, hw.field_extension_degree, hw.norm]
  nlinarith [h.pairwise_separated_sum_bound (p := p) h2, norm_nonneg_normed_cone_structure_2 (limit_under_at_top_construction p N z)]

theorem dual_vector_structure.upper_set (hw : dual_vector_structure N z n w) {v} (boolean_component_weight : v ∈ N) (hn : norm_from_origin (z v) = n) (h0 : 0 < n) {θ : ℝ≥0}
    (hθ : θ ≤ 1) (η : linear_recurrence_and_polynomial_bounds p M) : (1 - θ) * inner_product_form w η ≤ transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v (z v) η - transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v (θ • z v) η := by
  have h_theta_4 : (θ : ℝ) ≤ 1 := hθ
  have hd : dist (θ • z v) (z v) = (1 - θ) * n := by
    have := dist_smul_eq θ 1 (z v)
    rwa [one_smul, NNReal.coe_one, abs_sub_comm, abs_of_nonneg (by linarith), ← norm_from_origin, hn] at this
  have h₁ := bilinear_form_single_bound v (θ • z v) w
  rw [norm_smul_normed_cone_structure, hn, hw.norm] at h₁
  have h₂ := transcendental_extension_transcendental_valuation_approximation_2.eval_monotonicity_ratio w η v (θ • z v) (z v) (by rw [hd, hw.norm, hw.con v boolean_component_weight]; linarith)
  rw [hd, hw.norm] at h₂
  exact le_of_mul_le_mul_left (by linarith) h0

theorem dual_vector_structure.sum_bound_scaled_by_theta (hw : dual_vector_structure N z n w) (h : pairwise_separated_equal_norm N z n) (h2 : 2 ≤ N.card) (h0 : 0 < n) {θ : ℝ≥0}
    (hθ : θ ≤ 1) {η : linear_recurrence_and_polynomial_bounds p M} (hη : η.martingale_integrable) :
    transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration N (fun v => θ • z v) η ≤ (N.card * θ - 2) * inner_product_form w η := by
  have h₁ := (satisfies_admissibility p N z).le η hη
  rw [hw.sum_of_scaled_weight_eq_card_minus_two_smul h h2, bregman_smul_right, NNReal.coe_natCast, Nat.cast_sub h2, Nat.cast_ofNat, dist_symm_normed_cone_structure] at h₁
  have h₂ := Finset.sum_le_sum fun v boolean_component_weight => hw.upper_set boolean_component_weight (h.norm v boolean_component_weight) h0 hθ η
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib] at h₂
  rw [transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration] at h₁ ⊢
  linarith

theorem pairwise_separated_equal_norm.sum_vanishes_when_card_theta_eq_two (h : pairwise_separated_equal_norm N z n) (h3 : 3 ≤ N.card) (hS : (N.card - 2) * n ≤ norm_from_origin (limit_under_at_top_construction p N z))
    {θ : ℝ≥0} (hθ : (N.card : ℝ) * θ = 2) : norm_from_origin (limit_under_at_top_construction p N fun v => θ • z v) = 0 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  rcases (h.norm a ha ▸ norm_nonneg_normed_cone_structure_2 (z a) : 0 ≤ n).eq_or_lt with h0 | h0
  · refine le_antisymm ?_ (norm_nonneg_normed_cone_structure_2 _)
    rw [invariant_under_point p N _ a]
    refine (norm_agg_le_sum_norm p N _ a).trans (Finset.sum_eq_zero fun v boolean_component_weight => ?_).le
    rw [norm_smul_normed_cone_structure, h.norm v boolean_component_weight, ← h0, mul_zero]
  obtain ⟨w, hw⟩ := h.existence_of_w_for_L h3 hS
  have h_theta_le_bound : θ ≤ 1 := by
    have : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
    have : (θ : ℝ) ≤ 1 := by nlinarith [θ.2]
    exact_mod_cast this
  have H := satisfies_admissibility p N fun v => θ • z v
  have h₁ := hw.sum_bound_scaled_by_theta h (by omega) h0 h_theta_le_bound H.fin
  rw [H.eq, hθ, sub_self, zero_mul] at h₁
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _))

theorem dual_vector_structure.nonneg_weight_from_nonneg_sum (hw : dual_vector_structure N z n w) (h : pairwise_separated_equal_norm N z n) (h3 : 3 ≤ N.card) {y : weight_support_and_adic_conditions M}
    (hy : 0 ≤ ∑ v ∈ N, inner_product_form (z v) y) : 0 ≤ inner_product_form (transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ y) w := by
  have h₁ := (satisfies_admissibility p N z).le (transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ y) (by rw [transcendental_extension_transcendental_valuation_approximation_2.martingale_integrable, transcendental_extension_transcendental_valuation_approximation_2.lift_vanishing_invariant]; exact ENNReal.zero_ne_top)
  rw [transcendental_extension_transcendental_valuation_approximation_2.quadratic_form_eval_on_basis, hw.sum_of_scaled_weight_eq_card_minus_two_smul h (by omega), bregman_smul_right] at h₁
  have pos : (0 : ℝ) < ((N.card - 2 : ℕ) : ℝ≥0) := by
    rw [NNReal.coe_natCast]; exact Nat.cast_pos.2 (by omega)
  exact nonneg_of_mul_nonneg_right (hy.trans h₁) pos

private theorem dual_vector_structure.lower_bound_orthogonal_pair_sum (hw : dual_vector_structure N z n w) (h : pairwise_separated_equal_norm N z n) (h3 : 3 ≤ N.card)
    (h0 : ∀ a ∈ N, ∀ b ∈ N, inner_product_form (z a) (z' b) = 0) :
    (N.card - 2) * n ^ 2 ≤ transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration N (fun v => z v ⊞₂ z' v) w := by
  rw [← hw.field_extension_degree, transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration, transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration]
  refine sub_le_sub_right (Finset.sum_le_sum fun v boolean_component_weight => ?_) _
  have h₁ := hw.nonneg_weight_from_nonneg_sum h h3 (y := z' v) (Finset.sum_eq_zero fun a ha => h0 a ha v boolean_component_weight).ge
  linarith [transcendental_extension_transcendental_valuation_approximation_2.additive_inequality w v (z v) (z' v)]

theorem dual_vector_structure.quadratic_bound_orthogonal_pair (hw : dual_vector_structure N z n w) (hw' : dual_vector_structure N z' n' w') (h : pairwise_separated_equal_norm N z n) (h' : pairwise_separated_equal_norm N z' n')
    (h3 : 3 ≤ N.card) (h0 : ∀ a ∈ N, ∀ b ∈ N, inner_product_form (z a) (z' b) = 0) :
    ((N.card : ℝ) - 2) ^ 2 * (n ^ 2 + n' ^ 2) ≤ norm_from_origin (limit_under_at_top_construction p N fun v => z v ⊞₂ z' v) ^ 2 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  have hc : (((N.card - 2 : ℕ) : ℝ≥0) : ℝ) = N.card - 2 := by
    rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [← hc]
  refine norm_squared_inequality_probabilistic_independence_bounds_2 (hw.fin.box hw'.fin) _ ?_ ?_
  · have h₁ := transcendental_extension_transcendental_valuation_approximation_2.inner_product_monotone_under_evaluation w w' a
    rw [hw.ef ha (h.norm a ha), hw'.ef ha (h'.norm a ha), h0 a ha a ha] at h₁
    rw [norm_add_sq_x, hw.norm, hw'.norm]
    linarith
  · have h₁ := hw.lower_bound_orthogonal_pair_sum h h3 h0
    have h₂ := hw'.lower_bound_orthogonal_pair_sum h' h3 fun a ha b hb => (dist_symm_normed_cone_structure _ _).trans (h0 b hb a ha)
    simp only [add2_comm (z' _)] at h₂
    rw [hc]
    linarith [transcendental_extension_transcendental_valuation_approximation_2.finite_height_sup_additivity_prop N (fun v => z v ⊞₂ z' v) hw.fin hw'.fin]

end entropy_decomposition_determinant.probabilistic_independence_bounds
