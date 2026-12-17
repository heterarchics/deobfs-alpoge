import Mathlib
import Proofs.sym_matrix_analyticity
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses.compatible_embedding_structure
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
variable {G g r : ℕ}

theorem affine_set {S : neighborhood_structure r ℝ} (hS : S.IsSymm) {c t : ℝ} (h : ∀ i j, |S i j| ≤ c) (ht : r * c < t) :
    (S + t • (1 : neighborhood_structure r ℝ)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hS.add (isSymm_one.smul t)) fun x hx => ?_
  have h1 : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)
  have h2 : ∑ i, ∑ j, -(c / 2 * (x i * x i + x j * x j)) ≤ x ⬝ᵥ S *ᵥ x := Finset.sum_le_sum fun i _ => by
    rw [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have a := abs_le.1 (h i j)
    nlinarith [mul_nonneg (sub_nonneg.2 a.1) (sq_nonneg (x i + x j)), mul_nonneg (sub_nonneg.2 a.2) (sq_nonneg (x i - x j))]
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_left_comm _ (r : ℝ)] at h2
  rw [star_trivial, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have h3 := mul_lt_mul_of_pos_right ht h1
  change -(c / 2 * (r * (x ⬝ᵥ x) + r * (x ⬝ᵥ x))) ≤ _ at h2
  linarith

theorem symmetry_and_scalar_of_group_action (c : ℂ) : sym (restrict_upper (corner_pair g (1 : triplet_structure r))) = corner_pair g 1 ∧ c • corner_pair g (1 : triplet_structure r) = corner_pair g (c • 1) := by
  constructor
  · exact sym_is_symm_inv ((isSymm_zero.fromBlocks transpose_zero isSymm_one).submatrix _)
  · ext i j
    simp only [corner_pair, reindex_apply, Matrix.smul_apply, submatrix_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp

theorem shift (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) {β : ℂ → upper_triangle_function (g + r)} (hβ : AnalyticOnNhd ℂ β bounded_coefficient_condition_bounded_growth_radical) (hm : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, sym (β u) ∈ extended_siegel_domain g r) {C : ℝ}
    (hC : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ i j, |(at_5 (sym (β u)) i j).im| ≤ C * (1 + u.im)) : ∃ (N : ℝ) (w : upper_triangle_function (g + r)),
      AnalyticOnNhd ℂ (fun u => β u + (N * (u + I)) • w) bounded_coefficient_condition_bounded_growth_radical ∧ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β u + (N * (u + I)) • w ∈ transcendence_flatness_framework (g + r) ∧
        delta_i (sym (β u + (N * (u + I)) • w)) = delta_i (sym (β u)) ∧ abs_ev (sym (β u + (N * (u + I)) • w)) = abs_ev (sym (β u)) := by
  refine ⟨r * C + 1, restrict_upper (corner_pair g 1), fun u hu => (hβ u hu).add
    ((analyticAt_const.mul (analyticAt_id.add analyticAt_const)).smul analyticAt_const), fun u hu => ?_⟩
  obtain ⟨-, a1, -, a2⟩ := (ad_J_is_idempotent_cubed g r).1 _ (hm u hu)
  rw [transcendence_flatness_framework, Set.mem_setOf_eq, sym_additive, (symmetry_and_scalar_of_group_action 0).1, (symmetry_and_scalar_of_group_action _).2, a2]
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, -⟩ := (ad_J_is_idempotent_cubed g r).2.1 _ (hm u hu).2 (abs_ev (sym (β u))) _
    (a1.add (isSymm_one.smul (((r * C + 1 : ℝ) : ℂ) * (u + I))))
  refine ⟨((ad_J_is_idempotent_cubed g r).1 _ bound_iterated).2.2.1.2 ?_, k_leq_R_bound, card_le_two_pow_T⟩
  have h0 : 0 < u.im := hu
  rw [block_matrix_assembly]
  convert affine_set (a1.map im) (hC u hu) (t := (r * C + 1) * (1 + u.im)) (by linarith) using 1
  ext i j
  simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, add_im, smul_eq_mul]
  split_ifs
  · rw [mul_one, mul_one, im_ofReal_mul, add_im, I_im, add_comm u.im]
  · simp

theorem entropy_bound_nonneg {u : ℂ} (hu : u ∈ bounded_coefficient_condition_bounded_growth_radical) : 0 ≤ entropy_bound_function u := div_nonneg (sq_nonneg _) (le_of_lt hu)
theorem injectivity_of_triple_construction {a a' : matrix_over g ℚ} {b b' : is_product_function g r ℚ} {c c' : neighborhood_structure r ℚ} (h : six_zero_instance a b c = six_zero_instance a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨h1, h2, -, h3⟩ := fromBlocks_inj.1 ((reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r)).injective h)
  obtain rfl := (fromCols_inj h2).2
  exact ⟨h1, rfl, sub_left_injective (fromBlocks_inj.1 h3).2.1⟩
theorem bracket_is_symmetric (p q : is_product_function g r ℝ) : (make_tuple p q).IsSymm := by
  unfold Matrix.IsSymm make_tuple
  simp only [transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

theorem main_theorem_chain_one_result : main_theorem_chain_one_good_uniformization_hypotheses := by
  intro choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed delta_eq_difference unit_shift_lemma pa pb g r d e _ _ h S Γ H
  have ex : ∀ γ : Γ, ∃ (γ₀ : multiplicative_submultiplicative g) (b : is_product_function g r ℚ) (c : neighborhood_structure r ℚ), γ₀.1 = submatrix_top_left_sum_type γ.1.1 ∧ c.IsSymm ∧
      omega_is_good γ.1.1 = six_zero_instance (coord_is_special ℚ γ₀) b c := fun γ => by
    obtain ⟨h1, γ₀, b, c, h2, h3⟩ := (double_poly_map g r).2.2.1 γ.1 (H.h_fixes_low_vectors _ γ.2)
    obtain ⟨a, -, b', c', h4, h5⟩ := (((double_poly_map g r).1 ℚ).1 _).1 h1
    exact ⟨γ₀, b', c', h2, h4, h5.trans (by rw [(injectivity_of_triple_construction (h5.symm.trans h3)).1]; rfl)⟩
  choose π b c e1 e2 g_inverse_lipschitz using ex
  have sp : ∀ γ : multiplicative_submultiplicative g, coord_is_special ℚ γ ∈ symplecticGroup (Fin g) ℚ := fun γ => ((choice_q_H_pi_bound g).2.1 γ).1
  have mu := fun γ δ : Γ => injectivity_of_triple_construction ((g_inverse_lipschitz (γ * δ)).symm.trans ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans
    ((congrArg₂ (· * ·) (g_inverse_lipschitz γ) (g_inverse_lipschitz δ)).trans ((((double_poly_map g r).1 ℚ).2.2 _ (sp _) _ _).2.1 _ _ _))))
  have hc : ∀ y : upper_triangle_function (g + r), sym (restrict_upper (delta_i (sym y))) = delta_i (sym y) := fun y => sym_is_symm_inv (weighted_sum_matrix_is_symmetric y)
  have law : ∀ γ : Γ, ∀ p ∈ S, delta_i (sym (extend_action γ.1 p.2.1)) = multiplicative_action_instance (π γ).1 (delta_i (sym p.2.1)) ∧
      abs_ev (sym (extend_action γ.1 p.2.1)) = coord_is_special ℝ (π γ) * abs_ev (sym p.2.1) + map_to_real_x (b γ) ∧ at_5 (sym (extend_action γ.1 p.2.1)) = at_5 (sym p.2.1) +
        real_cast_bound_at_level (map_to_real_x (c γ) + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x (b γ)) (coord_is_special ℝ (π γ) * abs_ev (sym p.2.1))) := fun γ p hp => by
    have hm := H.mem p hp
    obtain ⟨a0, a1, -⟩ := (ad_J_is_idempotent_cubed g r).1 _ hm
    have a2 := ((ad_J_is_idempotent_cubed g r).2.1 (delta_i _) hm.2 (abs_ev (sym p.2.1)) _ a1).2.2.2.2 _ (sp (π γ)) (b γ) _ (e2 γ)
    rw [a0, ← g_inverse_lipschitz, show toR (coord_is_special ℚ (π γ)) = coord_is_special ℝ (π γ) by ext i j; simp [toR, coord_is_special]] at a2
    rw [((delta_eq_difference _ _).2 _ ((H.block_to_move_alt.mem p hp).2 _ γ.2)).2.1, (choice_q_H_pi_bound _).1, a2, (choice_q_H_pi_bound g).1]
    obtain ⟨-, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, -⟩ := (ad_J_is_idempotent_cubed g r).2.1 _ (((choice_q_H_pi_bound g).2.2.2 _ (sp (π γ))).2 (delta_i _) hm.2).1
      (coord_is_special ℝ (π γ) * abs_ev (sym p.2.1) + map_to_real_x (b γ)) _ (a1.add ((((e2 γ).map (Rat.cast : ℚ → ℝ)).add
        ((bracket_is_symmetric (map_to_real_x (b γ)) (coord_is_special ℝ (π γ) * abs_ev (sym p.2.1))).smul (2 : ℝ)⁻¹)).map ofReal))
    exact ⟨k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩
  refine ⟨{ pr := fun y => restrict_upper (delta_i (sym y))
            π := MonoidHom.mk' π fun γ δ => Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ))
              ((mu γ δ).1.trans (Matrix.map_mul (f := Int.castRingHom ℚ)).symm))
            analytic := fun p hp => ⟨sym_composed_analytic _, show sym _ ∈ symm_implies g from (hc _).symm ▸ (H.mem p hp).2⟩
            r_equivariance_under_sl2z := fun γ p hp => congrArg restrict_upper ((law γ p hp).1.trans (congrArg _ (hc _).symm))
            v := fun y => abs_ev (sym y)
            s₁ := fun y => (at_5 (sym y)).map re
            s₂ := fun y => (at_5 (sym y)).map im
            b := b
            c := c
            cocycle_property := ⟨e2, fun γ δ => (mu γ δ).2.1, fun γ δ => (mu γ δ).2.2⟩
            ran := fun p hp => ?_
            law := fun γ p hp => ⟨(law γ p hp).2.1, ?_, ?_⟩
            cr := fun p hp z => ?_
            grow_function := fun β hβ => ?_ }, fun x => ⟨rfl, rfl, rfl, rfl⟩, fun γ => ⟨e1 γ, g_inverse_lipschitz γ⟩⟩
  · obtain ⟨-, a1, a2, a3, -⟩ := pa g r _ (H.mem p hp)
    have a_le_t_minus_invR_times_J_with_Q := ((ad_J_is_idempotent_cubed g r).1 _ (H.mem p hp)).2.1
    exact ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q.map re, a_le_t_minus_invR_times_J_with_Q.map im⟩
  · rw [(law γ p hp).2.2]; ext i j
    simp only [map_apply, real_cast_bound_at_level, Matrix.add_apply (at_5 _), add_im, ofReal_im, add_zero]
  · rw [(law γ p hp).2.2, add_assoc]; ext i j; rfl
  · rw [upper_to_real_block, hc]; exact (pa g r _ (H.mem p hp)).2.2.2.2 z
  · obtain ⟨C, hC⟩ := H.grow_function β hβ
    obtain ⟨N, w, a1, a2⟩ := shift ad_J_is_idempotent_cubed (β := fun u => (β u).2.1)
      (fun u hu => analyticAt_fst.comp (analyticAt_snd.comp (hβ.analytic u hu))) (fun u hu => H.mem _ (hβ.mem u hu)) hC
    obtain ⟨C', hC'⟩ := unit_shift_lemma _ _ a1 fun u hu => (a2 u hu).1
    refine ⟨max C ((g + r : ℕ) * C'), fun u hu => ⟨?_, fun i j => (hC u hu i j).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg zero_le_one (le_of_lt hu)))⟩⟩
    have a3 := pb g r _ (a2 u hu).1
    rw [(a2 u hu).2.1, (a2 u hu).2.2] at a3
    rw [col_dual_map, upper_to_real_block, hc]
    refine a3.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (entropy_bound_nonneg hu)))
    rw [trace, ← Finset.sum_neg_distrib, mul_assoc]
    refine (Finset.sum_le_sum fun i _ => (neg_le_abs _).trans ((hC' u hu).2 (.inl i) (.inr i))).trans ?_
    simp

end theta_series_lie_algebra.good_uniformization_hypotheses.compatible_embedding_structure
