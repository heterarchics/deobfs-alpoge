import Mathlib
import Proofs.matrix_shift_invariants
import Proofs.uniformization_admissibility
import Proofs.polynomial_growth_subalgebra_2
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses.compatible_embedding_structure
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
variable {G g r : ℕ}

theorem quadratic_form_bound_via_inverse_matrix {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) {c t : ℝ} (h : ∀ i j, |Y⁻¹ i j| ≤ c) (ht : g * c < t)
    (h0 : 0 < t) (m : Fin g → ℝ) : m ⬝ᵥ m ≤ t * (m ⬝ᵥ Y *ᵥ m) := by
  have hs : Yᵀ = Y := hY.1
  have a1 := affine_set (S := -Y⁻¹) (IsSymm.neg hY.inv.1) (fun i j => by rw [Matrix.neg_apply, abs_neg]; exact h i j) ht
  have a2 := ((hY.inv.posSemidef.conjTranspose_mul_mul_same (t • Y - 1)).add a1.posSemidef).dotProduct_mulVec_nonneg m
  rw [conjTranspose_eq_transpose_of_trivial, show (t • Y - 1)ᵀ * Y⁻¹ * (t • Y - 1) + (-Y⁻¹ + t • 1) = t • (t • Y - 1) by
    simp only [transpose_sub, transpose_smul, transpose_one, hs, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, mul_nonsing_inv _ hY.det_pos.ne'.isUnit,
      nonsing_inv_mul _ hY.det_pos.ne'.isUnit]
    module, star_trivial, smul_mulVec, dotProduct_smul, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
    one_mulVec] at a2
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right a2 h0 |> fun h => h)

theorem exponential_bound_from_hypotheses_matrix_analyticity_and_symmetric_bounds : exponential_bound_from_hypotheses_good_uniformization_hypotheses := by
  rintro ad_J_is_idempotent_cubed unit_shift_lemma g r m _ U H β ⟨hβ, sym_implies, C₂, h2⟩
  obtain ⟨C₁, h1⟩ := H.grow_function
  have hm := fun u hu => H.mem _ (sym_implies (x := u) hu)
  obtain ⟨C, valuation_compat_2, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ i j, |(at_5 (sym (β u)) i j).im| ≤ C * (1 + u.im) := by
    have p_adic_prime_nonzero : 0 ≤ Real.log (2 + |C₂|) := Real.log_nonneg (by linarith [abs_nonneg C₂])
    refine ⟨|C₁| * (Real.log (2 + |C₂|) + |C₂|), by positivity, fun u hu i j => (h1 _ (sym_implies hu) i j).trans ?_⟩
    have h0 : 0 < u.im := hu
    rw [mul_assoc]
    refine mul_le_mul (le_abs_self _) ?_ (Real.log_nonneg (by linarith [norm_nonneg (U.x (β u))])) (abs_nonneg _)
    have a1 : 1 ≤ Real.exp (|C₂| * u.im) := Real.one_le_exp (by positivity)
    have a2 := (h2 u hu).trans (mul_le_mul (le_abs_self _) (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (le_abs_self C₂) h0.le)) (Real.exp_pos _).le (abs_nonneg _))
    have a3 := Real.log_le_log (x := 2 + ‖U.x (β u)‖) (y := (2 + |C₂|) * Real.exp (|C₂| * u.im)) (by positivity) (by linarith)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at a3
    nlinarith [mul_nonneg p_adic_prime_nonzero h0.le, abs_nonneg C₂]
  obtain ⟨N, w, a1, a2⟩ := shift ad_J_is_idempotent_cubed hβ hm hC
  obtain ⟨C', hC'⟩ := unit_shift_lemma _ _ a1 fun u hu => (a2 u hu).1
  have hs : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, restrict_upper (delta_i (sym (β u))) ∈ transcendence_flatness_framework g := fun u hu =>
    show sym _ ∈ symm_implies g from (sym_is_symm_inv (weighted_sum_matrix_is_symmetric _)).symm ▸ (hm u hu).2
  obtain ⟨C'', hC''⟩ := unit_shift_lemma g (fun u => restrict_upper (delta_i (sym (β u)))) (fun u hu => (sym_composed_analytic _).comp (hβ u hu)) hs
  obtain ⟨K, matrix_right_inverse, matrix_left_inverse, pair_four_eq_neg_2, K_difference_in_span, bounded_isotropic_set_cardinality⟩ : ∃ K : ℝ, 1 ≤ K ∧ 2 * C ≤ K ∧ |C'| * 5 + |N| * 3 * ‖w‖ ≤ K ∧ |C''| * 5 ≤ K ∧
      g * (|C''| * 5) < K := by
    have bound_iterated : 0 ≤ |C'| * 5 + |N| * 3 * ‖w‖ := by positivity
    have k_leq_R_bound : 0 ≤ |C''| * 5 := by positivity
    have card_le_two_pow_T : 0 ≤ g * (|C''| * 5) := by positivity
    refine ⟨1 + 2 * C + (|C'| * 5 + |N| * 3 * ‖w‖) + |C''| * 5 + g * (|C''| * 5), ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨K, matrix_right_inverse, fun u hx hy => ?_⟩
  have h0 : 0 < u.im := by linarith
  have hu : u ∈ bounded_coefficient_condition_bounded_growth_radical := h0
  have bound_iterated : u.im ≤ Real.exp (K * u.im) := by nlinarith [Real.add_one_le_exp (K * u.im)]
  have index_three := Real.exp_pos (K * u.im)
  have k_leq_R_bound : entropy_bound_function u ≤ 5 * Real.exp (K * u.im) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left bound_iterated (by norm_num))
    rw [entropy_bound_function, div_le_iff₀ h0, Complex.sq_norm, normSq_apply]
    simp only [add_re, I_re, add_zero, add_im, I_im]
    nlinarith [abs_le.1 hx]
  have card_le_two_pow_T : ‖u + I‖ ≤ 3 * Real.exp (K * u.im) := by
    have := norm_add_le u I
    have := norm_le_abs_re_add_abs_im u
    rw [norm_I, abs_of_pos h0] at *
    linarith
  have block_matrix_assembly : ∀ c : ℝ, c * entropy_bound_function u ≤ |c| * 5 * Real.exp (K * u.im) := fun c => by
    rw [mul_assoc]; exact mul_le_mul (le_abs_self c) k_leq_R_bound (entropy_bound_nonneg hu) (abs_nonneg c)
  refine ⟨⟨fun p => ((hC'' u hu).1 p).trans ((block_matrix_assembly _).trans (mul_le_mul_of_nonneg_right K_difference_in_span index_three.le)),
    quadratic_form_bound_via_inverse_matrix (hs u hu).2 (fun i j => ((hC'' u hu).2 (.inr i) (.inl j)).trans (block_matrix_assembly _)) ?_ (by positivity)⟩,
    fun p => le_trans ?_ (mul_le_mul_of_nonneg_right pair_four_eq_neg_2 index_three.le), fun i j => ?_⟩
  · rw [← mul_assoc]; exact mul_lt_mul_of_pos_right bounded_isotropic_set_cardinality index_three
  · have c1 := ((hC' u hu).1 p).trans (block_matrix_assembly _)
    have c2 := norm_sub_le ((β u + (N * (u + I)) • w) p) (N * (u + I) * w p)
    have abs_le_one_cases := mul_le_mul (mul_le_mul_of_nonneg_left card_le_two_pow_T (abs_nonneg N)) (norm_le_pi_norm w p) (norm_nonneg _) (by positivity)
    rw [show (β u + (N * (u + I)) • w) p - N * (u + I) * w p = β u p from add_sub_cancel_right _ _, norm_mul, norm_mul,
      norm_real, Real.norm_eq_abs] at c2
    linarith
  · refine (Real.exp_le_exp.2 ((hC u hu i j).trans (?_ : _ ≤ K * u.im))).trans (le_mul_of_one_le_left index_three.le matrix_right_inverse)
    nlinarith [mul_nonneg valuation_compat_2 (sub_nonneg.2 hy), mul_nonneg (sub_nonneg.2 matrix_left_inverse) h0.le]

theorem four_point_cayley_matrix (τ : triplet_structure g) : (fromRows τ (1 : triplet_structure g))ᴴ * (Matrix.J (Fin g) ℂ * fromRows τ (1 : triplet_structure g)) = τ - τᴴ := by
  rw [Matrix.J, fromBlocks_mul_fromRows, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  simp [sub_eq_neg_add]
theorem imaginary_part_map_invariance (γ : multiplicative_submultiplicative g) {τ τ' D : triplet_structure g} (hτ' : τ'.IsSymm)
    (h : coord_is_special ℂ γ * fromRows τ (1 : triplet_structure g) = fromRows τ' (1 : triplet_structure g) * D) (j : Fin g) : (τ j j).im =
      (fun i => (D i j).re) ⬝ᵥ τ'.map im *ᵥ (fun i => (D i j).re) + (fun i => (D i j).im) ⬝ᵥ τ'.map im *ᵥ fun i => (D i j).im := by
  have e1 : (coord_is_special ℂ γ)ᴴ * Matrix.J (Fin g) ℂ * coord_is_special ℂ γ = Matrix.J (Fin g) ℂ := by
    have left_kernel_of_one_minus_eps : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℂ) = Matrix.J (Fin g) ℂ := by
      ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
    have := congrArg (·.map (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.1 γ.2)
    simp only [Matrix.map_mul, left_kernel_of_one_minus_eps] at this
    rw [show (coord_is_special ℂ γ)ᴴ = γ.1ᵀ.map (Int.castRingHom ℂ) by ext i j; simp [coord_is_special]]
    exact this
  have e2 : τ - τᴴ = Dᴴ * ((τ' - τ'ᴴ) * D) := by
    rw [← four_point_cayley_matrix, ← four_point_cayley_matrix, ← e1, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ (coord_is_special ℂ γ)ᴴ, ← conjTranspose_mul, h, e1,
      conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have g_inverse_lipschitz := congrArg (fun A : triplet_structure g => (A j j).im) e2
  simp only [Matrix.mul_apply, Finset.mul_sum, im_sum, Matrix.sub_apply, conjTranspose_apply, sub_im, star_def, conj_im,
    sub_neg_eq_add] at g_inverse_lipschitz
  refine mul_left_cancel₀ two_ne_zero ?_
  rw [two_mul (τ j j).im, g_inverse_lipschitz]
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib, map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hτ'.apply i k]
  simp only [mul_im, mul_re, sub_re, sub_im, conj_re, conj_im]
  ring

theorem growth_bound_from_hypotheses_matrix_analyticity_and_symmetric_bounds : growth_bound_from_hypotheses_good_uniformization_hypotheses := by
  intro a2 delta_eq_difference prove_group_action_analyticity g M 𝒯 hL
  obtain ⟨-, -, -, kernel_nonzero, -, -, analyticity_hyp_2, -⟩ := a2 g M 𝒯 hL
  obtain ⟨-, -, c', c, η, hc, hcc, -, h_main_bound_2, -, hB⟩ := hL
  obtain ⟨C, δ, hδ, h_frobenius_defect_eq⟩ := hB.decay
  refine ⟨1 + g.factorial * c⁻¹ ^ g / δ ^ 2, g, fun v boolean_component_weight X hX hs => ?_⟩
  obtain ⟨γ, hγ⟩ := h_main_bound_2 _ boolean_component_weight
  replace hγ := boundedness_decreases hc hcc hγ
  obtain ⟨-, e1, e2, -⟩ := (prove_group_action_analyticity g v).2 γ ((delta_eq_difference g).2.2.2 γ v boolean_component_weight).1
  rw [e1] at e2
  have bound_iterated : ∀ (m : Fin g → ℝ) (i), c ^ 2 * m i ^ 2 ≤ m ⬝ᵥ (multiplicative_action_instance γ.1 (sym v)).map im *ᵥ m := fun m i => by
    refine le_trans ?_ (hγ.2.2.2.1 m)
    rw [sq c, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (hγ.2.1 i) (sq_nonneg _)).trans (Finset.single_le_sum
      (f := fun i => (multiplicative_action_instance γ.1 (sym v) i i).im * m i ^ 2) (fun k _ => mul_nonneg (hc.le.trans (hγ.2.1 k)) (sq_nonneg _))
      (Finset.mem_univ i))) hc.le
  have k_leq_R_bound : ∀ i j, ‖den γ.1 (sym v) i j‖ ≤ c⁻¹ * X := fun i j => by
    have a1 := (add_le_add (bound_iterated _ i) (bound_iterated _ i)).trans_eq (imaginary_part_map_invariance γ hγ.1.1 e2 j).symm
    have a2 := (im_le_norm _).trans (hs.1 (fintype_index j j))
    rw [← sym_eval_eq v j j] at a2
    rw [le_inv_mul_iff₀ hc]
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    rw [mul_pow, Complex.sq_norm, normSq_apply]
    nlinarith
  have card_le_two_pow_T : ‖(den γ.1 (sym v)).det‖ ≤ g.factorial * (c⁻¹ * X) ^ g := by
    have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) k_leq_R_bound
    rwa [Fintype.card_fin, nsmul_eq_mul] at this
  obtain ⟨⟨i, hi⟩, -⟩ := h_frobenius_defect_eq _ hγ
  have block_matrix_assembly := pow_le_pow_left₀ hδ.le (hi.trans (norm_le_pi_norm _ i)) 2
  rw [analyticity_hyp_2 γ _ boolean_component_weight] at block_matrix_assembly
  have le_two_pow_T := norm_pos_iff.2 (kernel_nonzero _ boolean_component_weight)
  have poly_struct_invariance : ‖rational_theta_series M (sym v)‖⁻¹ ^ 2 ≤ g.factorial * c⁻¹ ^ g / δ ^ 2 * X ^ g := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), inv_pow, inv_mul_le_iff₀' (by positivity), mul_assoc _ _ (X ^ g),
      ← mul_pow]
    exact block_matrix_assembly.trans (mul_le_mul_of_nonneg_right card_le_two_pow_T (by positivity))
  have p_adic_quotient_comp := one_le_pow₀ hX (n := g)
  nlinarith [sq_nonneg (‖rational_theta_series M (sym v)‖⁻¹ - 1), inv_pos.2 le_two_pow_T]

end theta_series_lie_algebra.good_uniformization_hypotheses.compatible_embedding_structure
